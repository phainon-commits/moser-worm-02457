"""Verify and cold-build the Moser upper-bound proof release."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FINAL = ("UpperSealMain", "UpperAudit")
LEGACY = ("WormUpperBound", "UpperAudit")
PINS = {
    "MoserWorm/Common/Defs.lean": "5b4091672f2bf5861c2593de2660bef1a02e63b29ff7b4784be156cf0f4d497a",
    "MoserWorm/Common/Area.lean": "85600b138af47069b4810551ede4450dc6fd0c78b884c7662feb5eaccb0f3b6e",
    "upstream/lake-manifest.json": "a2323ba6f033407c12387daf05949ba0b9aabd203c9cb864df61a9e635fc111c",
}
FORBIDDEN = frozenset("sorry admit axiom axioms sorryAx unsafe implemented_by extern csimp".split())
EXTERNAL_ROOTS = frozenset("Init Lean Std Mathlib Aesop Batteries Cli ImportGraph LeanSearchClient Plausible ProofWidgets Qq".split())
MODULE = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:(?:public|private|meta|all)\s+)*(.*?)\s*$")
WORD = re.compile(r"[^\W\d][\w'!?]*")
LEX = re.compile(r'''--[^\n]*|/-|r(#+)?"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|«[^»]*»|[^\W\d][\w'!?]*''', re.S)
BUILD_SUFFIXES = frozenset(".olean .ilean .c .o .trace .pyc .dll .so .dylib".split())
BUILD_DIRS = frozenset((".git", ".lake", "__pycache__", "replay-logs"))


def now():
    return datetime.now(timezone.utc).isoformat()


def scan(source, label):
    """Blank literals and nested comments, preserving newlines."""
    pos = 0
    output = []
    while match := LEX.search(source, pos):
        output.append(source[pos:match.start()])
        token = match[0]
        end = match.end()
        if token == "/-":
            depth = 1
            for marker in re.finditer(r"/-|-/", source[end:]):
                depth += 1 if marker[0] == "/-" else -1
                if depth == 0:
                    end += marker.end()
                    break
            if depth:
                raise ValueError(f"{label}: unclosed block comment")
        elif token.startswith('r') and token.endswith('"'):
            closing = '"' + (match[1] or "")
            at = source.find(closing, end)
            if at < 0:
                raise ValueError(f"{label}: unclosed raw string")
            end = at+len(closing)
        elif token.startswith("«") and token[1:-1] in FORBIDDEN:
            output.append(" "+token[1:-1]+" ")
            pos = end
            continue
        elif WORD.fullmatch(token):
            output.append(token)
            pos = end
            continue
        output.append(re.sub(r"[^\r\n]", " ", source[match.start():end]))
        pos = end
    output.append(source[pos:])
    return "".join(output)


def inventory(root):
    files = {}
    for base, dirs, names in os.walk(root):
        for name in dirs+names:
            path = Path(base)/name
            if path.is_symlink() or (hasattr(path,"is_junction") and path.is_junction()):
                raise ValueError(f"Symlink or junction in inputs: {path}")
        dirs[:] = sorted(d for d in dirs if d not in BUILD_DIRS)
        for name in sorted(names):
            path = Path(base)/name
            relative = path.relative_to(root).as_posix()
            if relative=="manifest.json" or path.suffix in BUILD_SUFFIXES:
                continue
            if not path.is_file():
                raise ValueError(f"Input is not a regular file: {path}")
            files[relative] = sha256(path.read_bytes()).hexdigest()
    return files


def verify_audit_log(result):
    marker = re.findall(r"\bUPPER_AUDIT_OK\s+coverage=(\d+)\s+bound=(\d+)\s+tight=(\d+)\b", result)
    expected = ("UpperSeal.worm_upper_bound", "UpperSeal.moser_optimalArea_lt", "UpperSeal.moser_optimalArea_lt_tight")
    if len(marker)!=1 or any(int(n)<=0 for n in marker[0]):
        raise ValueError("UpperAudit three-count marker missing or invalid")
    for name, count in zip(expected, marker[0]):
        reports = re.findall(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]", result, re.S)
        if len(reports)!=1:
            raise ValueError(f"UpperAudit axiom report missing or repeated for {name}")
        entries = [part.strip() for part in reports[0].split(",") if part.strip()]
        if len(entries)!=int(count) or len(set(entries))!=len(entries):
            raise ValueError(f"UpperAudit axiom count or uniqueness mismatch for {name}")


def build_levels(graph):
    todo = set(graph)
    done = set()
    levels = []
    while todo:
        batch = sorted(name for name in todo if set(graph[name]["deps"]) <= done)
        if not batch:
            raise ValueError(f"Local import cycle: {sorted(todo)}")
        levels.append(batch)
        done.update(batch)
        todo.difference_update(batch)
    return levels


def capture(root, targets):
    files = inventory(root)
    for f, expected in PINS.items():
        if files.get(f)!=expected:
            raise ValueError(f"Frozen definition or dependency changed: {f}")
    if (root/"upstream/lean-toolchain").read_text(encoding="utf-8").strip()!=f"leanprover/lean4:v{VERSION}":
        raise ValueError("Frozen Lean toolchain mismatch")
    paths = {}
    for rel in files:
        if rel.endswith(".lean"):
            module = rel[:-5].replace("/", ".")
            if not MODULE.fullmatch(module) or rel!=module.replace(".","/")+".lean":
                raise ValueError(f"Non-canonical Lean module path: {rel}")
            paths[module] = rel
    if len({m.casefold() for m in paths})!=len(paths):
        raise ValueError("Case-insensitive module name collision")
    if not set(targets).issubset(paths):
        raise ValueError(f"Missing release targets: {set(targets)-paths.keys()}")
    graph = {}
    for module, rel in paths.items():
        lexical = scan((root/rel).read_bytes().decode("utf-8-sig"),rel)
        deps = []
        for line_no, line in enumerate(lexical.splitlines(),1):
            forbidden = {w[0] for w in WORD.finditer(line)} & FORBIDDEN
            if re.match(r'^\s*#print\s+axioms\b',line):
                forbidden.discard("axioms")
            if forbidden:
                raise ValueError(f"{rel}:{line_no}: forbidden Lean token(s): {', '.join(sorted(forbidden))}")
            if match := IMPORT.match(line):
                names = match[1].split()
                if any(not MODULE.fullmatch(n) for n in names):
                    raise ValueError(f"{rel}:{line_no}: cannot parse import {line.strip()!r}")
                missing = [n for n in names if n not in paths and n.split(".")[0] not in EXTERNAL_ROOTS]
                if missing:
                    raise ValueError(f"{rel}:{line_no}: missing local import(s): {', '.join(missing)}")
                deps.extend(n for n in names if n in paths)
        graph[module] = {"file":rel,"deps":sorted(set(deps))}
    build_levels(graph)
    return files,graph


def verify_inputs(root,legacy=False):
    targets = LEGACY if legacy else FINAL
    manifest = json.loads((root/"manifest.json").read_bytes())
    if manifest.get("lean")!=VERSION or manifest.get("mathlib")!=MATHLIB:
        raise ValueError("Manifest toolchain pins mismatch")
    if not legacy and (manifest.get("schema")!=2 or manifest.get("lean_commit")!=LEAN_COMMIT or tuple(manifest.get("targets",()))!=targets):
        raise ValueError("Manifest release targets or schema mismatch")
    files,graph = capture(root,targets)
    recorded = manifest["files"]
    for f, expected in recorded.items():
        if files.get(f)!=expected:
            raise ValueError(f"Missing or SHA256 mismatch: {f}")
    extras = sorted(files.keys()-recorded.keys())
    if extras:
        raise ValueError(f"Unmanifested inputs: {extras}")
    canonical = {m:{"file":item["file"],"deps":sorted(set(item["deps"]))}
                 for m,item in manifest["modules"].items()}
    if canonical!=graph:
        differing = set(canonical)^set(graph)
        differing.update(m for m in set(canonical)&set(graph) if canonical[m]!=graph[m])
        raise ValueError(f"Local dependency graph mismatch: {sorted(differing)}")
    return files,graph


def executable(value):
    path = shutil.which(str(value))
    if not path:
        raise ValueError(f"Executable not found: {value}")
    return Path(path).resolve()


def command(args,cwd,env,logs,name):
    start = now()
    vector = list(map(str,args))
    result = subprocess.run(vector,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=False)
    output = result.stdout.decode("utf-8","replace")
    (logs/f"{name}.log").write_text(output,encoding="utf-8")
    (logs/f"{name}.json").write_text(json.dumps(dict(command=vector,start=start,end=now(),
        exit=result.returncode),indent=2)+"\n",encoding="utf-8")
    print(f"{name}: {result.returncode}",flush=True)
    if result.returncode:
        raise RuntimeError(f"{name} failed. See {logs}/{name}.log")
    return output


def source_bindings(root,files,graph):
    """Bind every module to its local inputs, recursively through its imports."""
    bindings={}
    include=re.compile(r"\b(?:include_str|include_bytes)\b")
    literal=re.compile(r'\s*"([A-Za-z0-9_./-]+)"')

    def visit(name):
        if name in bindings:
            return bindings[name]
        relative=graph[name]["file"]
        source=root/relative
        raw=source.read_text(encoding="utf-8-sig")
        embeds={}
        for match in include.finditer(scan(raw,relative)):
            token=literal.match(raw,match.end())
            if token is None:
                raise ValueError(f"{relative}: unsupported include expression")
            request=Path(token[1])
            if request.is_absolute() or ".." in request.parts:
                raise ValueError(f"{relative}: nonlocal include {request}")
            embedded=(Path(relative).parent/request).as_posix()
            if embedded not in files:
                raise ValueError(f"{relative}: unbound include {embedded}")
            embeds[embedded]=files[embedded]
        local={dep:visit(dep)["binding_sha256"] for dep in graph[name]["deps"]}
        record=dict(source=relative,source_sha256=files[relative],
                    include_str=embeds,local_imports=local)
        key=sha256(json.dumps(record,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        bindings[name]=dict(**record,binding_sha256=key)
        return bindings[name]

    for name in graph:
        visit(name)
    return bindings



def all_module_check(checker,src,env,logs,graph):
    """Independently replay each project module without expanding to all imports."""
    summary=logs/"leanchecker-coverage.json"
    modules={name:{"status":"pending"} for name in sorted(graph)}

    def save():
        result=dict(expected=len(modules),
                    verified=sum(r["status"]=="passed" for r in modules.values()),
                    modules=modules)
        temporary=summary.with_suffix(".tmp")
        temporary.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        temporary.replace(summary)

    save()
    for name in modules:
        receipt_name=f"leanchecker-{name}"
        try:
            output=command((checker,"--verbose",name),src,env,logs,receipt_name)
            reported=re.findall(r"^replaying ([\w.']+)\s*$",output,re.M)
            if reported!=[name]:
                raise RuntimeError(f"Independent replay coverage mismatch for {name}: {reported}")
            modules[name]={"status":"passed","receipt":receipt_name+".json","reported":reported}
        except (OSError,RuntimeError) as error:
            modules[name]={"status":"failed","receipt":receipt_name+".json","error":str(error)}
            save()
            raise
        save()
    print(f"Independently replayed {len(modules)} project modules. Coverage: {summary}",flush=True)



def replay(args,files,graph):
    if not args.work_parent or not args.mathlib:
        raise ValueError("Full replay requires --work-parent and --mathlib")
    tool = executable(args.lean)
    checker = executable(args.leanchecker or tool.with_name("leanchecker"+tool.suffix))
    mathlib = args.mathlib.resolve(strict=True)
    parent = args.work_parent.resolve()
    parent.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="upper-replay-",dir=parent))
    src,logs,temp = (work/name for name in ("src","logs","temp"))
    for path in (src,logs,temp):
        path.mkdir()
    print(f"Replay workspace: {work}",flush=True)
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LEAN_","GIT_"))}
    env.update(TMP=str(temp),TEMP=str(temp),TMPDIR=str(temp),PYTHONDONTWRITEBYTECODE="1",
               GIT_OPTIONAL_LOCKS="0",PATH=str(tool.parent)+os.pathsep+env.get("PATH",""))
    version = command((tool,"--version"),src,env,logs,"lean-version")
    if f"version {VERSION}," not in version or f"commit {LEAN_COMMIT}," not in version:
        raise ValueError(f"Pinned Lean mismatch: {version.strip()}")
    head = command(("git","rev-parse","--verify","HEAD^{commit}"),mathlib,env,logs,"mathlib-head")
    if head.strip()!=MATHLIB:
        raise ValueError(f"Pinned Mathlib HEAD mismatch: {head.strip()}")
    math_cache = mathlib/".lake/build/lib/lean"
    if not (math_cache/"Mathlib").is_dir():
        raise ValueError(f"Mathlib Lean cache missing: {math_cache}")
    if args.toolchain_only:
        print("Lean and Mathlib pins verified",flush=True)
        return
    packages = mathlib/".lake/packages"
    env["LEAN_PATH"] = os.pathsep.join(map(str,(src,math_cache,*sorted(packages.glob("*/.lake/build/lib/lean")))))
    for rel,digest in files.items():
        raw = (args.source/rel).read_bytes()
        if sha256(raw).hexdigest()!=digest:
            raise ValueError(f"Input changed after validation: {rel}")
        copy = src/rel
        copy.parent.mkdir(parents=True,exist_ok=True)
        copy.write_bytes(raw)
    (logs/"inputs.json").write_text(json.dumps(dict(files=files,modules=graph),indent=2)+"\n",encoding="utf-8")

    bindings=source_bindings(src,files,graph)
    (logs/"module-bindings.json").write_text(json.dumps(bindings,sort_keys=True,indent=2)+"\n",encoding="utf-8")

    def build(module):
        target = src/graph[module]["file"]
        result = command((tool,"-s","131072","--root="+str(src),"-o",target.with_suffix(".olean"),target),
                         src,env,logs,module)
        if re.search(r"\bsorryAx\b|uses .sorry.",result):
            raise RuntimeError(f"Unexpected placeholder in {module} build output")
        if module=="UpperAudit" and not args.legacy_inputs:
            verify_audit_log(result)


    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for batch in build_levels(graph):
            list(pool.map(build,batch))
    all_module_check(checker,src,env,logs,graph)
    print(f"Verified {len(graph)} cold-built modules. Logs: {logs}",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument("--work-parent",type=Path)
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--leanchecker")
    parser.add_argument("--mathlib",type=Path)
    parser.add_argument("--jobs",type=int,default=2)
    parser.add_argument("--check-inputs",action="store_true")
    parser.add_argument("--toolchain-only",action="store_true")
    parser.add_argument("--legacy-inputs",action="store_true",help="test historical release schema and targets")
    args = parser.parse_args()
    if args.jobs<1:
        parser.error("--jobs must be positive")
    try:
        args.source = args.source.resolve(strict=True)
        files,graph = verify_inputs(args.source,args.legacy_inputs)
        print(f"Verified {len(files)} input hashes and {len(graph)} module entries",flush=True)
        if args.check_inputs:
            bindings=source_bindings(args.source,files,graph)
            print(f"Verified {sum(len(r['include_str']) for r in bindings.values())} module payload references",flush=True)
        else:
            replay(args,files,graph)
    except (KeyError,OSError,TypeError,ValueError,RuntimeError) as error:
        parser.exit(1,f"Verification failed: {error}\n")


if __name__=="__main__":
    main()

