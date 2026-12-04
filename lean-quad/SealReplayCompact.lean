import SealCompactDecoding
namespace UpperSealData.Compact
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def layoutsPayload : List String := [
  include_str "compact-tables-000.json",
  include_str "compact-tables-001.json",
  include_str "compact-tables-002.json",
  include_str "compact-tables-003.json",
  include_str "compact-tables-004.json",
  include_str "compact-tables-005.json",
  include_str "compact-tables-006.json",
  include_str "compact-tables-007.json",
  include_str "compact-tables-008.json",
  include_str "compact-tables-009.json",
  include_str "compact-tables-010.json",
  include_str "compact-tables-011.json",
  include_str "compact-tables-012.json",
  include_str "compact-tables-013.json",
  include_str "compact-tables-014.json",
  include_str "compact-tables-015.json",
  include_str "compact-tables-016.json",
  include_str "compact-tables-017.json",
  include_str "compact-tables-018.json",
  include_str "compact-tables-019.json",
  include_str "compact-tables-020.json",
  include_str "compact-tables-021.json"
]
def primitivesPayload : List String := [
  include_str "compact-rows-000.json",
  include_str "compact-rows-001.json",
  include_str "compact-rows-002.json",
  include_str "compact-rows-003.json",
  include_str "compact-rows-004.json",
  include_str "compact-rows-005.json",
  include_str "compact-rows-006.json",
  include_str "compact-rows-007.json",
  include_str "compact-rows-008.json",
  include_str "compact-rows-009.json",
  include_str "compact-rows-010.json",
  include_str "compact-rows-011.json",
  include_str "compact-rows-012.json",
  include_str "compact-rows-013.json",
  include_str "compact-rows-014.json",
  include_str "compact-rows-015.json",
  include_str "compact-rows-016.json",
  include_str "compact-rows-017.json",
  include_str "compact-rows-018.json",
  include_str "compact-rows-019.json",
  include_str "compact-rows-020.json",
  include_str "compact-rows-021.json",
  include_str "compact-rows-022.json",
  include_str "compact-rows-023.json",
  include_str "compact-rows-024.json",
  include_str "compact-rows-025.json",
  include_str "compact-rows-026.json",
  include_str "compact-rows-027.json",
  include_str "compact-rows-028.json",
  include_str "compact-rows-029.json",
  include_str "compact-rows-030.json",
  include_str "compact-rows-031.json",
  include_str "compact-rows-032.json",
  include_str "compact-rows-033.json",
  include_str "compact-rows-034.json",
  include_str "compact-rows-035.json",
  include_str "compact-rows-036.json",
  include_str "compact-rows-037.json",
  include_str "compact-rows-038.json",
  include_str "compact-rows-039.json",
  include_str "compact-rows-040.json",
  include_str "compact-rows-041.json",
  include_str "compact-rows-042.json",
  include_str "compact-rows-043.json"
]
def terminalsPayload : List String := [
  include_str "compact-terminals-000.json",
  include_str "compact-terminals-001.json",
  include_str "compact-terminals-002.json",
  include_str "compact-terminals-003.json",
  include_str "compact-terminals-004.json",
  include_str "compact-terminals-005.json",
  include_str "compact-terminals-006.json",
  include_str "compact-terminals-007.json",
  include_str "compact-terminals-008.json",
  include_str "compact-terminals-009.json",
  include_str "compact-terminals-010.json",
  include_str "compact-terminals-011.json",
  include_str "compact-terminals-012.json",
  include_str "compact-terminals-013.json",
  include_str "compact-terminals-014.json",
  include_str "compact-terminals-015.json",
  include_str "compact-terminals-016.json",
  include_str "compact-terminals-017.json",
  include_str "compact-terminals-018.json",
  include_str "compact-terminals-019.json",
  include_str "compact-terminals-020.json",
  include_str "compact-terminals-021.json",
  include_str "compact-terminals-022.json",
  include_str "compact-terminals-023.json",
  include_str "compact-terminals-024.json",
  include_str "compact-terminals-025.json",
  include_str "compact-terminals-026.json",
  include_str "compact-terminals-027.json",
  include_str "compact-terminals-028.json",
  include_str "compact-terminals-029.json",
  include_str "compact-terminals-030.json",
  include_str "compact-terminals-031.json",
  include_str "compact-terminals-032.json",
  include_str "compact-terminals-033.json",
  include_str "compact-terminals-034.json",
  include_str "compact-terminals-035.json",
  include_str "compact-terminals-036.json",
  include_str "compact-terminals-037.json",
  include_str "compact-terminals-038.json",
  include_str "compact-terminals-039.json",
  include_str "compact-terminals-040.json",
  include_str "compact-terminals-041.json",
  include_str "compact-terminals-042.json",
  include_str "compact-terminals-043.json",
  include_str "compact-terminals-044.json",
  include_str "compact-terminals-045.json",
  include_str "compact-terminals-046.json",
  include_str "compact-terminals-047.json",
  include_str "compact-terminals-048.json",
  include_str "compact-terminals-049.json",
  include_str "compact-terminals-050.json",
  include_str "compact-terminals-051.json",
  include_str "compact-terminals-052.json",
  include_str "compact-terminals-053.json",
  include_str "compact-terminals-054.json",
  include_str "compact-terminals-055.json",
  include_str "compact-terminals-056.json",
  include_str "compact-terminals-057.json",
  include_str "compact-terminals-058.json",
  include_str "compact-terminals-059.json",
  include_str "compact-terminals-060.json",
  include_str "compact-terminals-061.json",
  include_str "compact-terminals-062.json",
  include_str "compact-terminals-063.json",
  include_str "compact-terminals-064.json",
  include_str "compact-terminals-065.json",
  include_str "compact-terminals-066.json",
  include_str "compact-terminals-067.json",
  include_str "compact-terminals-068.json",
  include_str "compact-terminals-069.json",
  include_str "compact-terminals-070.json",
  include_str "compact-terminals-071.json",
  include_str "compact-terminals-072.json",
  include_str "compact-terminals-073.json",
  include_str "compact-terminals-074.json",
  include_str "compact-terminals-075.json",
  include_str "compact-terminals-076.json",
  include_str "compact-terminals-077.json",
  include_str "compact-terminals-078.json",
  include_str "compact-terminals-079.json",
  include_str "compact-terminals-080.json",
  include_str "compact-terminals-081.json",
  include_str "compact-terminals-082.json",
  include_str "compact-terminals-083.json",
  include_str "compact-terminals-084.json",
  include_str "compact-terminals-085.json",
  include_str "compact-terminals-086.json",
  include_str "compact-terminals-087.json",
  include_str "compact-terminals-088.json",
  include_str "compact-terminals-089.json",
  include_str "compact-terminals-090.json",
  include_str "compact-terminals-091.json",
  include_str "compact-terminals-092.json",
  include_str "compact-terminals-093.json"
]

def layoutsResult := readMany layout layoutsPayload
def primitivesResult := readMany primitive primitivesPayload
def rowsResult := readMany terminalPair terminalsPayload

def layouts : Array (Array Point) := layoutsResult.toOption.getD #[]
def primitives : Array Primitive := primitivesResult.toOption.getD #[]
def rows : Array (LeafRecipe × Leaf) := rowsResult.toOption.getD #[]

def layoutNormals (i : Nat) : Array Point := layouts[i]!

def primitiveValid (p : Primitive) : Bool :=
  p.table < layouts.size && exactRowCheck (layoutNormals p.table) p

def leafValid (r : LeafRecipe × Leaf) : Bool :=
  r.1.table < layouts.size && leafRecipeCheck primitives r.1 r.2

theorem layouts_count : layouts.size = 507 := by native_decide
theorem primitives_count : primitives.size = 11172 := by native_decide
theorem terminals_count : rows.size = 23879 := by native_decide

theorem primitives_verified : primitives.all primitiveValid = true := by native_decide
theorem leaves_verified : rows.all leafValid = true := by native_decide

theorem packedRow_checked (i : Nat) (hi : i < rows.size) :
    leafRecipeCheck primitives rows[i].1 rows[i].2 = true := by
  have h : leafValid rows[i] = true := (Array.all_eq_true.mp leaves_verified) i hi
  exact (Bool.and_eq_true_iff.mp h).2

theorem packedTerminal_checked (i : Nat) (hi : i < rows.size) :
    RefinedUpper.check (terminal (packedLeaf primitives rows[i].1 rows[i].2)) = true :=
  (checkedLeafRecipe (packedRow_checked i hi)).2.2

#print axioms layouts_count
#print axioms primitives_count
#print axioms terminals_count
#print axioms primitives_verified
#print axioms leaves_verified
#print axioms packedTerminal_checked
end UpperSealData.Compact
