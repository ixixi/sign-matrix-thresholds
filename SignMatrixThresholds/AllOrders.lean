module

public import SignMatrixThresholds.Diagonal

/-! A comparison for every prime window length admitting a nonempty class. -/

@[expose] public section

namespace SignMatrixThresholds
variable {N m : ℕ}

theorem least_budget (N m : ℕ) : ∃ r, IsLeast {r | MatrixBudget N m r} r := by
  classical
  have he : ∃ r, MatrixBudget N m r := by
    refine ⟨Fintype.card (Word N), ?_⟩
    intro Y hi _ _
    exact ⟨Y,hi,fun X Z => by simp,Matrix.rank_le_card_width _⟩
  exact ⟨Nat.find he, Nat.find_spec he, fun _ h => Nat.find_min' he h⟩

theorem gap_add_previous (hm : 0 < m) (hN : 2*m ≤ N) :
    gap N m + N.choose (m-1) = N.choose m := by
  apply Nat.sub_add_cancel
  simpa [Nat.sub_add_cancel hm] using
    (Nat.choose_le_succ_of_lt_half_left (show m-1 < N/2 by omega))

theorem low_orders (hm : 0 < m) (hs : m ≤ 2) (hN : 2*m ≤ N) :
    gap N m < N.choose 2 + N + 1 ∧
    (m = 2 → N.choose 2 + N + 1 = gap N m + 2*N + 1) := by
  have hg := gap_add_previous hm hN
  interval_cases m <;> norm_num at hg ⊢ <;> omega

theorem order_two_family (hN : 4 ≤ N) :
    (8*2*(N-2+1) < N^2+3*N ↔ 12 ≤ N) ∧
    ∃ r, IsLeast {r | MatrixBudget N 2 r} r ∧ gap N 2 + 2*N + 1 ≤ r := by
  constructor
  · by_cases h : 12 ≤ N
    · have he : N^2+3*N = 8*2*(N-2+1) + (N-12)*(N-1) + 4 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [show 12+k-2 = 10+k by omega,show 12+k-1 = 11+k by omega,
          show 12+k-12 = k by omega]
        ring
      omega
    · have := Nat.lt_of_not_ge h
      interval_cases N <;> decide
  obtain ⟨r,hr⟩ := least_budget N 2
  refine ⟨r,hr,?_⟩
  have hb := (matrix_budget_iff _ _ _).mp hr.1
  obtain ⟨A,_,ha,hq⟩ := hb staircase (staircase_maximal (by decide) hN)
  rw [← (low_orders (m := 2) (by decide) le_rfl hN).2 rfl]
  exact (staircase_lower ha).trans hq

/-- The obstruction is independent of the primality of the window length. -/
theorem obstruction_all (hm : 0 < m) (hN : 2*m ≤ N)
    (hx : m ≤ 2 ∨ N^2+3*N ≤ 8*m*(N-m+1)) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A := by
  rcases hx with hs|hs
  · exact ⟨staircase,staircase_maximal hm hN,matrix_invariant _ _,
      fun _ ha => lt_of_lt_of_le (low_orders hm hs hN).1 (staircase_lower ha)⟩
  rcases lt_or_ge N (4*m) with ht|ht
  · refine ⟨ends N m,ends_maximal hm hN,matrix_invariant _ _,fun A ha => ?_⟩
    obtain ⟨hg,hv,_⟩ := short_gap hm hN ht
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (hg.trans hv)) (edge_lower hN ha)
  · exact above_exact hm ht hs

theorem approximation_all (hm : 4 ≤ m) (hN : 2*m ≤ N) (hp : (m+1).Prime)
    (hx : 8*m*(N-m+1) < N^2+3*N) {f : Table} (hf : Signed N f) (hd : Divisible N m f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m := by
  have ht : 4*m ≤ N := by
    by_contra! h
    exact (short_gap (by omega) hN h).2.2.not_ge hx.le
  exact below_exact hm ht hp hx hf hd

theorem all_orders_crossing (hN : 2*m ≤ N) (hp : (m+1).Prime) :
    ∃ r, IsLeast {r | MatrixBudget N m r} r ∧
      (r < gap N m ↔ 4 ≤ m ∧ 8*m*(N-m+1) < N^2+3*N) ∧
      (gap N m < r ↔ m ≤ 2 ∨ N^2+3*N ≤ 8*m*(N-m+1)) := by
  have hm : 0 < m := by have := hp.two_le; omega
  have hthree : m ≠ 3 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime (3+1)) hp
  by_cases hx : 4 ≤ m ∧ 8*m*(N-m+1) < N^2+3*N
  · have ht : 4*m ≤ N := by
      by_contra! h
      exact (short_gap hm hN h).2.2.not_ge hx.2.le
    obtain ⟨r,hr,hl,hu⟩ := matrix_exact_crossing hx.1 ht hp
    exact ⟨r,hr,by omega,by omega⟩
  obtain ⟨r,hr⟩ := least_budget N m
  obtain ⟨f,hf,_,hl⟩ := obstruction_all hm hN (by omega)
  obtain ⟨A,_,ha,hq⟩ := (matrix_budget_iff _ _ _).mp hr.1 f hf
  have hg := (hl A ha).trans_le hq
  exact ⟨r,hr,by omega,by omega⟩

end SignMatrixThresholds
