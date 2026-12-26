module

public import SignMatrixThresholds.EightMinors
public import SignMatrixThresholds.EightFree
public import SignMatrixThresholds.SymmetryQuestion

/-! A separation of the least uniform rank bounds beyond order two. -/

@[expose] public section
namespace SignMatrixThresholds

/-- The unrestricted minimum is bounded from above. The invariant minimum is exact. -/
theorem order_four_cost :
    ∃ s, IsLeast {r | FreeBudget 8 4 r} s ∧ s ≤ 239 ∧ s + 3 ≤ 242 ∧
      IsLeast {r | MatrixBudget 8 4 r} 242 := by
  obtain ⟨s,hs⟩ := least_free 8 4
  have hu := hs.2 Eight.free_upper
  exact ⟨s,hs,hu,by omega,Eight.invariant_exact⟩

theorem higher_even_cost : HigherEvenCost := by
  obtain ⟨s,hs,hle,hlt,hr⟩ := order_four_cost
  exact ⟨8,4,by decide,by decide,by decide,
    (positive_cost_iff hr hs).mpr (by omega)⟩

/-- The order-four example leaves the same existence question at order three. -/
def EvenCubicCost : Prop := ∃ N : ℕ, N % 2 = 0 ∧ 6 ≤ N ∧ PositiveCost N 3

end SignMatrixThresholds
