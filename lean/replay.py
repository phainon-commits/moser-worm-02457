"""Rebuild the bundled application proofs with Lean 4.33.1 and its pinned mathlib cache."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
from hashlib import sha256
import argparse,json,os,subprocess,sys
D=Path(__file__).resolve().parent
def main():
 cli=argparse.ArgumentParser(description=__doc__)
 cli.add_argument('--lean',type=Path,required=True,help='path to Lean 4.33.1 executable')
 cli.add_argument('--mathlib',type=Path,required=True,help='mathlib checkout with its downloaded oleans')
 cli.add_argument('--jobs',type=int,default=2)
 cli.add_argument('--check-inputs',action='store_true')
 args=cli.parse_args()
 manifest=json.loads((D/'manifest.json').read_bytes());files=manifest['files'];modules=manifest['modules']
 for f,h in files.items():
    if sha256((D/f).read_bytes()).hexdigest()!=h:raise ValueError('SHA256 mismatch: '+f)
 if args.check_inputs:
    print('verified',len(files),'input hashes');return
 tool=args.lean.resolve();math=args.mathlib.resolve();lib=tool.parent.parent/'lib/lean'
 env=dict(os.environ,TEMP=str(D),TMP=str(D),PYTHONDONTWRITEBYTECODE='1',PATH=str(tool.parent)+os.pathsep+os.environ['PATH'],
     LEAN_PATH=os.pathsep.join(map(str,[D,lib,math/'.lake/build/lib/lean',*[p/'.lake/build/lib/lean' for p in (math/'.lake/packages').iterdir()]])))
 version=subprocess.check_output([str(tool),'--version'],env=env,cwd=D,text=True)
 if 'version 4.33.1,' not in version:raise ValueError(version)
 if os.name=='nt' and D.drive.upper()!='E:':raise ValueError('extract the project onto E: before building')
 out=D/'replay-logs';out.mkdir(exist_ok=True)
 def build(module):
    f=D/modules[module]['file'];t0=datetime.now(timezone.utc)
    run=subprocess.run([str(tool),'-s','131072','--root='+str(D),'-o',str(f.with_suffix('.olean')),str(f)],cwd=D,env=env,capture_output=True)
    t1=datetime.now(timezone.utc);output=(run.stdout+run.stderr).decode('utf8','replace')
    (out/(module+'.json')).write_text(json.dumps(dict(start=t0.isoformat(),end=t1.isoformat(),seconds=(t1-t0).total_seconds(),exit=run.returncode,output=output),indent=2),'utf8')
    print(module,run.returncode,flush=True)
    if run.returncode or 'sorryAx' in output:raise RuntimeError('See '+str(out/(module+'.json')))
 done=set()
 with ThreadPoolExecutor(max(1,args.jobs)) as pool:
    while len(done)<len(modules):
        ready=[m for m in modules if m not in done and done.issuperset(modules[m]['deps'])]
        if not ready:raise RuntimeError('dependency cycle')
        list(pool.map(build,ready));done.update(ready)
 print('Finished:',version.strip(), 'and',len(modules),'proof modules')
if __name__=='__main__':main()
