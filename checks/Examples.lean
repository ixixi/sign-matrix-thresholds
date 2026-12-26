module

import SignMatrixThresholds

open SignMatrixThresholds

example (f : Table) (hs : Signed 75 f) (hd : Divisible 75 10 f) :
    ∃ A : Mat 75, Invariant A ∧ Matches 2 A (matrix 75 f) ∧ qrank A < gap 75 10 :=
  below_transition (by decide) (by decide) (by decide) (by decide) (by decide) hs hd

example :
    ∃ f : Table, Maximal 75 12 f ∧ Invariant (matrix 75 f) ∧
      ∀ A : Mat 75, Matches 2 A (matrix 75 f) → gap 75 12 < qrank A :=
  above_transition (by decide) (by decide) (by decide)

example : contrast 4 (fun i => (-1 : ℤ)^i) = 16 := by decide
example : contrast 4 (fun i => if i = 2 then -1 else (-1 : ℤ)^i) = 4 := by decide

example : IsLeast {r | MatrixBudget 12 2 r} 134 ∧ IsLeast {s | FreeBudget 12 2 s} 129 :=
  order_two_exact (by decide)

example : IsLeast {r | MatrixBudget 33 3 r} 5018 ∧ IsLeast {s | FreeBudget 33 3 s} 5018 :=
  cubic_exact_odd (by decide) (by decide)

example : ∃ r, IsLeast {r | MatrixBudget 26 4 r} r ∧ r ≤ 12144 ∧ 12144 < gap 26 4 :=
  example_twenty_six

example : ∃ r s, IsLeast {r | MatrixBudget 16 3 r} r ∧ IsLeast {s | FreeBudget 16 3 s} s ∧
    1007 ≤ s ∧ s ≤ r ∧ r ≤ 1074 := by
  obtain ⟨r,s,hr,hs,h₁,h₂,h₃⟩ := cubic_bounds (by decide : 15 ≤ 16)
  rw [show cubicCost 16 = 1074 by decide,show Binary.penalty 16 = 67 by decide] at h₃
  exact ⟨r,s,hr,hs,by omega,h₁,h₂⟩

example : PositiveCost 12 2 :=
  (positive_cost_iff twelve_exact.1 twelve_exact.2).mpr (by decide)

example : ¬ PositiveCost 33 3 := by
  obtain ⟨hi,hf⟩ := cubic_exact_odd (by decide : 15 ≤ 33) (by decide)
  rw [positive_cost_iff hi hf]
  exact Nat.lt_irrefl _

example : PositiveCost 8 4 := by
  obtain ⟨s,hs,hle,hlt,hr⟩ := order_four_cost
  exact (positive_cost_iff hr hs).mpr (by omega)

example : ¬ MatrixBudget 8 4 239 :=
  fun h => (by decide : ¬242 ≤ 239) (Eight.invariant_exact.2 h)

example : HigherEvenCost := higher_even_cost

-- Matrix dimensions for the binary elimination in Section 7.
example : Fintype.card (Layer 8 4) = 70 ∧
    (small 8 4).card = 93 ∧ 3 * (small 8 4).card = 279 := by
  rw [layer_card,card_small]
  decide +kernel
-- Extreme moduli and the order-four rank obstruction.
example (f : Table) : ∃ A, TailLift 7 4 f 0 A :=
  cutoff_no_windows (by decide)

example (f : Table) (d : ℤ) :
    (∃ A, TailLift 8 0 f d A) ↔ Common 8 0 f d :=
  harmonic_cutoff.symm

example : (∃ A, TailLift 8 4 Eight.signs 16 A) ∧ ¬ ∃ A, TailLift 8 4 Eight.signs 32 A := by
  rw [maximal_cutoff Eight.signs_maximal,maximal_cutoff Eight.signs_maximal]
  decide

example : ∃ A, TailLift 8 4 Eight.signs 4 A ∧ gap 8 4 < qrank A := by
  obtain ⟨A,hA⟩ := cutoff_counterexample.2.1
  exact ⟨A,hA,lt_of_lt_of_le (by decide : gap 8 4 < 242)
    (Eight.invariant_lower hA.1 hA.2.1)⟩

example : Module.finrank Binary.K Eight.fixed + Module.finrank Binary.K Eight.diffs = 53 := by
  rw [Eight.fixed_dim,Eight.diffs_dim]
