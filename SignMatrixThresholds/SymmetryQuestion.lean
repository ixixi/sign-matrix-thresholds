module

public import SignMatrixThresholds.CubicCrossing
public import SignMatrixThresholds.SharperBounds

/-! Measuring strict separation of two uniform bounds. -/

@[expose] public section
namespace SignMatrixThresholds
variable {N m r s : ℕ}

/-- A uniform budget suffices for unrestricted lifts and fails for invariant lifts. -/
def PositiveCost (N m : ℕ) : Prop :=
  ∃ t, FreeBudget N m t ∧ ¬ MatrixBudget N m t

/-- The existence question at higher orders. -/
def HigherEvenCost : Prop :=
  ∃ N m : ℕ, N % 2 = 0 ∧ 3 ≤ m ∧ 2*m ≤ N ∧ PositiveCost N m

theorem positive_cost_iff (hr : IsLeast {r | MatrixBudget N m r} r)
    (hs : IsLeast {s | FreeBudget N m s} s) :
    PositiveCost N m ↔ s < r := by
  constructor
  · rintro ⟨t,hf,hi⟩
    by_contra! h
    apply hi
    intro Y hY hsign hcommon
    obtain ⟨A,ha,he,hq⟩ := hr.1 Y hY hsign hcommon
    exact ⟨A,ha,he,hq.trans (h.trans (hs.2 hf))⟩
  exact fun h => ⟨s,hs.1,fun hi => (not_le_of_gt h) (hr.2 hi)⟩

/-- Even-length upper bounds on twice the symmetry cost, in the two stated ranges. -/
theorem even_cost_bound (hn : N%2 = 0)
    (h : m = 3 ∧ 16 ≤ N ∨ 4 ≤ m ∧ 4*m ≤ N ∧ (m+1).Prime) :
    ∃ r s, IsLeast {r | MatrixBudget N m r} r ∧ IsLeast {s | FreeBudget N m s} s ∧
      s ≤ r ∧ 2*(r-s) ≤ (if m = 3 then 9*N-10 else 5*N-2) := by
  rcases h with ⟨rfl,hN⟩ | ⟨hm,hN,hp⟩
  · obtain ⟨r,s,hr,hs,hle,hu,hl⟩ := cubic_bounds (by omega : 15 ≤ N)
    rw [Binary.penalty,ite_eq_left hn] at hl
    exact ⟨r,s,hr,hs,hle,by rw [ite_eq_left rfl]; omega⟩
  obtain ⟨r,s,hr,hs,_,hle,_,hu⟩ := budgets_together (by omega) hN hp
  rw [ite_eq_left hn] at hu
  exact ⟨r,s,hr,hs,hle,by rw [ite_eq_right (by omega : m ≠ 3)]; omega⟩

end SignMatrixThresholds
