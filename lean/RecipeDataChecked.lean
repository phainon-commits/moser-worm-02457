import RecipeData

namespace WormRecipes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tablesCertified : allTables = true := by native_decide
theorem rowsCertified : validRows = true := by native_decide

theorem rowCertified (i : Nat) (hi : i < 8715) : checkRow i = true := by
  have h := rowsCertified
  simp only [validRows, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)

theorem rejectedWrongRoutingTable :
    checkTable 0 {byGeometry 0 with rt := 1} = false := by native_decide
theorem rejectedWrongGeometryNumeral :
    checkTable 1 (byGeometry 0) = false := by native_decide

#print axioms tablesCertified
#print axioms rowsCertified
#print axioms rowCertified
#print axioms rejectedWrongRoutingTable
#print axioms rejectedWrongGeometryNumeral

end WormRecipes
