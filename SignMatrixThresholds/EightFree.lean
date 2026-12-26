module

public import SignMatrixThresholds.EightFreeRank
public import SignMatrixThresholds.EightDims
public import SignMatrixThresholds.SymmetryCost

/-! The unrestricted uniform budget in length eight and order four. -/

@[expose] public section
namespace SignMatrixThresholds.Eight

theorem free_upper : FreeBudget 8 4 239 := by
  apply free_iff.mpr
  intro f hf
  obtain ⟨B,hB,hr⟩ := binary_lift (signed_entries hf.1)
  refine ⟨B,hB,hr.trans (Nat.add_le_add_right ((binary_bound hf).trans ?_) 1)⟩
  exact Nat.add_le_add (Nat.add_le_add le_rfl fixed_bound) diffs_bound

end SignMatrixThresholds.Eight
