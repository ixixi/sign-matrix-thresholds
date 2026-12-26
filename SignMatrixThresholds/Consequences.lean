module

public import SignMatrixThresholds.AllOrders

/-! The simpler sufficient conditions follow for every admissible length. -/

@[expose] public section

namespace SignMatrixThresholds
variable {N m : ℕ}

theorem cutoff_signs (hm : 0 < m) (hN : 4*m ≤ N) :
    N + 8*m ≤ 3*N ∧ 3*N < 4*N + 8*m ∧
    8*m*(N-m+1) = 8*m*(N-m)+8*m ∧
    (8*m*(N-m) ≤ N^2 → 8*m*(N-m+1) < N^2+3*N) ∧
    (N^2+4*N ≤ 8*m*(N-m) → N^2+3*N < 8*m*(N-m+1)) := by
  rw [mul_add,mul_one]
  omega

theorem wide_order (hm : 2 ≤ m) (hN : 2*m ≤ N) (ht : N ≤ 4*m) :
    N^2+4*N ≤ 8*m*(N-m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 2*m+k-m = m+k by omega]
  linarith [Nat.mul_le_mul_left k (show k ≤ 2*m by omega),
    Nat.mul_le_mul_left k hm, Nat.mul_le_mul_left m hm]

theorem simple_window {k : ℕ}
    (hmN : 2*m ≤ N) (hkN : 2*k ≤ N)
    (hm₁ : N^2 < 8*m*(N-m)) (hm₂ : 8*m*(N-m) < N^2+4*N)
    (hk₁ : N^2 < 8*k*(N-k)) (hk₂ : 8*k*(N-k) < N^2+4*N) : m = k := by
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hm₁
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk₁
  by_cases hN : 4 ≤ N
  · apply window_unique _ _ hm₁ hm₂ hk₁ hk₂
    · by_contra! h
      exact hm₂.not_ge (wide_order (by omega) hmN h.le)
    · by_contra! h
      exact hk₂.not_ge (wide_order (by omega) hkN h.le)
  · omega

theorem below_simple (hm : 4 ≤ m) (hN : 2*m ≤ N) (hp : (m+1).Prime)
    (hx : 8*m*(N-m) ≤ N^2) {f : Table} (hf : Signed N f) (hd : Divisible N m f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m := by
  have ht : 4*m ≤ N := by
    by_contra! h
    have := wide_order (by omega) hN h.le
    omega
  exact below_exact hm ht hp ((cutoff_signs (by omega) ht).2.2.2.1 hx) hf hd

theorem above_simple (hm : 0 < m) (hN : 2*m ≤ N) (hx : N^2+4*N ≤ 8*m*(N-m)) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A := by
  apply obstruction_all hm hN
  right
  rcases lt_or_ge N (4*m) with ht|ht
  · exact (short_gap hm hN ht).2.2.le
  · exact ((cutoff_signs hm ht).2.2.2.2 hx).le

theorem ratio_transition (hm : 4 ≤ m) (hN : 2*m ≤ N) (hp : (m+1).Prime) :
    ((m : ℝ) ≤ critical*N → ∀ f : Table, Maximal N m f →
      ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m) ∧
    (critical*N+1 ≤ (m : ℝ) → ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A) := by
  constructor
  · exact fun h _ hf => below_simple hm hN hp ((critical_iff_full hN).1.mp h) hf.1 hf.2.1
  intro h
  apply above_simple (by omega) hN
  rcases le_total N (4*m) with hw|hw
  · exact wide_order (by omega) hN hw
  have he : critical*N ≤ ((m-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have ht := (critical_iff_full (show 2*(m-1) ≤ N by omega)).2.mp he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le hw
  rw [show m-1 = k by omega,show N-k = 4+3*k+t by omega, ht', hk] at ht
  rw [show N-m = 3*m+t by omega,ht',hk]
  linarith

theorem ratio_crossing (hm : 4 ≤ m) (hN : 2*m ≤ N) (hp : (m+1).Prime) :
    ∃ r, IsLeast {r | MatrixBudget N m r} r ∧
      ((m : ℝ) ≤ critical*N → r < gap N m) ∧
      (critical*N+1 ≤ (m : ℝ) → gap N m < r) := by
  obtain ⟨r,hr⟩ := least_budget N m
  have hr' := (matrix_budget_iff _ _ _).mp hr.1
  obtain ⟨hb,ha⟩ := ratio_transition hm hN hp
  refine ⟨r,hr,?_,?_⟩
  · intro h
    have hbud : Budget N m (gap N m-1) := by
      intro f hf
      obtain ⟨A,hi,he,hlt⟩ := hb h f hf
      exact ⟨A,hi,he,by omega⟩
    have hle := hr.2 ((matrix_budget_iff _ _ _).mpr hbud)
    obtain ⟨A,_,_,hlt⟩ := hb h _ (staircase_maximal (by omega) hN)
    omega
  · intro h
    obtain ⟨f,hf,_,ht⟩ := ha h
    obtain ⟨A,_,he,hle⟩ := hr' f hf
    exact (ht A he).trans_le hle

theorem short_example :
    Nat.Prime (4+1) ∧ 8*4*(26-4+1)+18 = 26^2+3*26 ∧
    4 * volume 26 4 + (26-2*4+1)*(26+1) = 12321 ∧ gap 26 4 = 12350 ∧
    ∃ r, IsLeast {r | MatrixBudget 26 4 r} r ∧ r ≤ 12321 ∧ r < gap 26 4 := by
  obtain ⟨r,hr,_,hu⟩ := threshold_bounds (N := 26) (m := 4) (by decide) (by decide) (by decide)
  have he : 4 * volume 26 4 + (26-2*4+1)*(26+1) = 12321 := by decide
  have hg : gap 26 4 = 12350 := by decide
  simp_rw [matrix_budget_iff]
  exact ⟨by decide,by decide,he,hg,r,hr,by omega,by omega⟩

theorem order_two_at_twelve :
    8*2*(12-2+1)+4 = 12^2+3*12 ∧ gap 12 2 = 54 ∧
    ∃ r, IsLeast {r | MatrixBudget 12 2 r} r ∧ 79 ≤ r ∧ gap 12 2 < r := by
  have hg : gap 12 2 = 54 := by decide
  obtain ⟨r,hr,hl⟩ := (order_two_family (N := 12) (by decide)).2
  exact ⟨by decide,hg,r,hr,by omega,by omega⟩

end SignMatrixThresholds
