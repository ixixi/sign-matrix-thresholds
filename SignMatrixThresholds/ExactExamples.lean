module

public import SignMatrixThresholds.ExactTransition

/-! A counterexample outside the order range and two previously undecided pairs. -/

@[expose] public section

namespace SignMatrixThresholds

theorem order_two_exception :
    Nat.Prime (2+1) ∧ 4*2 ≤ 12 ∧ 8*2*(12-2+1) < 12^2+3*12 ∧ gap 12 2 = 54 ∧
    ∃ r : ℕ, IsLeast {r | MatrixBudget 12 2 r} r ∧ 59 ≤ r ∧ gap 12 2 < r := by
  obtain ⟨r,hr,hl,_⟩ := threshold_bounds (N := 12) (m := 2) (by decide) (by decide) (by decide)
  have ht : 4 * volume 12 2 + (12-2*2-1) = 59 := by decide
  have hg : gap 12 2 = 54 := by decide
  simp_rw [matrix_budget_iff]
  exact ⟨by decide,by decide,by decide,hg,r,hr,by omega,by omega⟩

theorem window_examples :
    (40^2 < 8*6*(40-6) ∧ 8*6*(40-6) < 40^2+4*40 ∧
      8*6*(40-6+1) + 40 = 40^2+3*40 ∧
      ∃ r : ℕ, IsLeast {r | MatrixBudget 40 6 r} r ∧ r < gap 40 6) ∧
    (189^2 < 8*28*(189-28) ∧ 8*28*(189-28) < 189^2+4*189 ∧
      8*28*(189-28+1) = 189^2+3*189 ∧
      ∃ r : ℕ, IsLeast {r | MatrixBudget 189 28 r} r ∧ gap 189 28 < r) := by
  obtain ⟨r,hr,hl,_⟩ := matrix_exact_crossing (N := 40) (m := 6)
    (by decide) (by decide) (by decide)
  obtain ⟨s,hs,_,hu⟩ := matrix_exact_crossing (N := 189) (m := 28)
    (by decide) (by decide) (by decide)
  exact ⟨⟨by decide,by decide,by decide,r,hr,hl.mpr (by decide)⟩,
    ⟨by decide,by decide,by decide,s,hs,hu.mpr (by decide)⟩⟩

end SignMatrixThresholds
