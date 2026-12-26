module

public import SignMatrixThresholds.Critical
public import SignMatrixThresholds.Orbits
public import Mathlib.Tactic.IntervalCases

/-! A quadratic comparison for the least uniform budget modulo four. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset
variable {N m : ℕ}

/-- The error in the first volume inequality has a short recurrence. -/
theorem volume_remainder (hN : 4*m ≤ N) :
    ∃ e : ℕ, m * N.choose m = (N-2*m+2) * volume N m + e ∧
      (N-2*m+1)*e + 2*volume N m ≤ 2*m*volume N m ∧
      (6*m ≤ N → 2*m*volume N m ≤ (N-2*m+1)*e + 5*volume N m) := by
  induction m with
  | zero => exact ⟨0,by simp [volume]⟩
  | succ m ih =>
    obtain ⟨e,he,hu,hl⟩ := ih (by omega)
    have hv : volume N (m+1) = volume N m + N.choose m := sum_range_succ _ _
    have h₁ : (m+1)*N.choose (m+1) = N.choose m * ((N-2*m)+m) := by
      rw [mul_comm, Nat.choose_succ_right_eq, show N-m = N-2*m+m by omega]
    have h₂ : N-2*m + 2 = N-2*(m+1) + 4 := by omega
    have h₃ : N-2*m + 1 = N-2*(m+1) + 3 := by omega
    have he' : e ≤ volume N m := by
      linarith [(volume_estimate (show 4*m ≤ N by omega)).2]
    rw [h₂] at he
    rw [h₃] at hu hl
    rw [show N-2*m = N-2*(m+1)+2 by omega] at h₁
    refine ⟨e + 2*volume N m, ?_, ?_, ?_⟩
    · rw [hv,h₁]
      linarith
    · rw [hv]
      linarith
    · intro h
      have hb : 4 * volume N m ≤ N.choose m := by
        by_cases hm : m = 0
        · simp [hm,volume]
        apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
        linarith [Nat.mul_le_mul_right (volume N m) (show 4*m ≤ N-2*(m+1)+4 by omega)]
      rw [hv]
      linarith [hl (by omega)]

/-- Parity removes 1 and 3. A quadratic identity rules out 2 modulo 9. -/
theorem quadratic_separation (h : m ≤ N) (hx : 8*m*(N-m+1) < N^2+3*N) :
    8*m*(N-m+1)+4 ≤ N^2+3*N := by
  have hpar : 2 ∣ N^2+3*N - 8*m*(N-m+1) := by
    have he : ∀ n j : ZMod 2, n^2+3*n - 8*j*(n-j+1) = 0 := by decide
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    rw [Nat.cast_sub hx.le]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h,Nat.cast_ofNat,
      Nat.cast_one]
    exact he _ _
  by_contra! hlt
  have he : N^2+3*N = 8*m*(N-m+1)+2 := by omega
  have he' := congrArg (Nat.cast : ℕ → ℤ) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h,Nat.cast_ofNat,
    Nat.cast_one] at he'
  let x : ℤ := 2*N-8*m+3
  let y : ℤ := 4*m-1
  have hid : x^2-2*y^2 = 15 := by unfold x y; linarith
  have hm : ∀ a b : ZMod 3, a^2-2*b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have hc := congrArg (Int.cast : ℤ → ZMod 3) hid
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
    show (15 : ZMod 3) = 0 by decide] at hc
  obtain ⟨hx',hy'⟩ := hm _ _ hc
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx'
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy'
  have hbad : (9 : ℤ) ∣ 15 := by
    refine ⟨a^2-2*b^2, ?_⟩
    rw [← hid,ha,hb]
    norm_num
    ring
  exact (by decide : ¬ (9 : ℤ) ∣ 15) hbad

theorem binomial_quartic (hn : 40 ≤ N) (hm : 6 ≤ m) (hN : 4*m ≤ N) :
    (N+1)^4 < N.choose m := by
  have hmono : N.choose 6 ≤ N.choose m := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  apply lt_of_lt_of_le _ hmono
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.factorial 6)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 40+k-3 = 37+k by omega, show 40+k-2 = 38+k by omega,
    show 40+k-4 = 36+k by omega, show 40+k-5 = 35+k by omega]
  linarith [Nat.zero_le (k^6),Nat.zero_le (k^5),Nat.zero_le (k^4),
    Nat.zero_le (k^3),Nat.zero_le (k^2)]

theorem quadratic_identity (hN : 4*m ≤ N) :
    (N-2*m+1)*(N-2*m+1+1) + 2*m + 8*m*(N-m+1) =
      4*m*(N-m+1) + (N^2+3*N) + 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 4*m+k-m = 3*m+k by omega, show 4*m+k-2*m = 2*m+k by omega]
  ring

/-- Compare the cost of the extreme rows and columns with the layer gap.
    The equality is written without subtraction in the natural numbers. -/
theorem gap_remainder_identity (hm : 1 ≤ m) (hN : 4*m ≤ N)
    {e : ℕ} (he : m*N.choose m = (N-2*m+2)*volume N m + e) :
    m*(N-m+1)*gap N m + (8*m*(N-m+1) + 2*m)*volume N m =
      (4*m*(N-m+1)+N^2+3*N+2)*volume N m + (N-2*m+1)*e := by
  have hg := gap_identity hm hN
  have hid := quadratic_identity hN
  linarith only [congrArg (fun x => m*x) hg, congrArg (fun x => (N-2*m+1)*x) he,
    congrArg (fun x => x*volume N m) hid]

/-- On the obstruction side no primality condition or large-N cut-off is needed. -/
theorem gap_at_most_edge (hm : 1 ≤ m) (hN : 4*m ≤ N) (hx : N^2+3*N ≤ 8*m*(N-m+1)) :
    gap N m ≤ 4 * volume N m := by
  obtain ⟨e,he,hu,_⟩ := volume_remainder hN
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m*(N-m+1) by positivity)
  linarith only [gap_remainder_identity hm hN he, hu, Nat.mul_le_mul_right (volume N m) hx]

/-- The strict branch is already in the lower sixth of the layers. -/
theorem six_le_of_quadratic (hm : 4 ≤ m) (hN : 4*m ≤ N)
    (hx : 8*m*(N-m+1) < N^2+3*N) : 6*m ≤ N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 4*m+k-m = 3*m+k by omega] at hx
  by_contra! h
  have hk : k ≤ 2*m := by omega
  linarith [Nat.mul_le_mul hk hk,Nat.mul_le_mul_left m hm]

/-- The strict branch of the test absorbs the full cost of the interior. -/
theorem edge_cost_large (hn : 40 ≤ N) (hm : 4 ≤ m) (hN : 4*m ≤ N)
    (hx : 8*m*(N-m+1) < N^2+3*N) :
    4 * volume N m + (N-2*m+1)*(N+1) < gap N m := by
  let r := N-2*m+1
  let p := N-m+1
  have hh : 6*m ≤ N := six_le_of_quadratic hm hN hx
  have hprod : p*p*r ≤ (N+1)^3 := by
    rw [show (N+1)^3 = (N+1)*(N+1)*(N+1) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold p; omega) (by unfold p; omega))
      (by unfold r; omega)
  have hmargin : ∃ a : ℕ, 8*m*(N-m+1) + a + 3 ≤ N^2+3*N ∧
      p*p*r*(N+1) < a * N.choose m := by
    by_cases hk : 6 ≤ m
    · refine ⟨1, ?_, ?_⟩
      · have hs := quadratic_separation (by omega : m ≤ N) hx
        omega
      · rw [one_mul]
        apply lt_of_le_of_lt _ (binomial_quartic hn hk hN)
        rw [show (N+1)^4 = (N+1)^3*(N+1) by ring]
        exact Nat.mul_le_mul_right _ hprod
    · refine ⟨N+1, ?_, ?_⟩
      · have ht : 8*m*(N-m+1) ≤ N*N := Nat.mul_le_mul (by omega) (by omega)
        linarith
      · rw [mul_comm (N+1)]
        exact Nat.mul_lt_mul_of_pos_right (hprod.trans_lt (binomial_large hn hm hN))
          (by omega)
  obtain ⟨a,ha,hb⟩ := hmargin
  have hmb : m*N.choose m ≤ p*volume N m := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
    have hk' : m = k+1 := by omega
    have hp' : p = N-k := by unfold p; omega
    rw [hp',hk',mul_comm (k+1),Nat.choose_succ_right_eq, mul_comm (N.choose k)]
    apply Nat.mul_le_mul_left
    rw [volume,sum_range_succ]
    omega
  have hcost : m*p * (r*(N+1)) < a * volume N m := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    linarith only [Nat.mul_lt_mul_of_pos_left hb (show 0 < m by omega),
      Nat.mul_le_mul_left a hmb]
  obtain ⟨e,he,_,hl⟩ := volume_remainder hN
  have hid := gap_remainder_identity (by omega) hN he
  unfold p r at hcost
  apply Nat.lt_of_mul_lt_mul_left (a := m*(N-m+1))
  linarith only [hid, hl hh, hcost, Nat.mul_le_mul_right (volume N m) ha]

/-- In the strict branch N < 40 implies 4 ≤ m ≤ 6 and 6m ≤ N.
    All remaining cases are decided by kernel reduction. -/
theorem edge_cost_small (hn : N < 40) (hm : 4 ≤ m) (hN : 4*m ≤ N)
    (hx : 8*m*(N-m+1) < N^2+3*N) :
    4 * volume N m + (N-2*m+1)*(N+1) < gap N m := by
  have hh : 6*m ≤ N := six_le_of_quadratic hm hN hx
  have hm' : m ≤ 6 := by omega
  interval_cases m <;> interval_cases N <;> first | (exfalso; exact (by decide : ¬ _) hx) | decide

theorem edge_cost_below_gap (hm : 4 ≤ m) (hN : 4*m ≤ N)
    (hx : 8*m*(N-m+1) < N^2+3*N) :
    4 * volume N m + (N-2*m+1)*(N+1) < gap N m := by
  rcases lt_or_ge N 40 with hn|hn
  · exact edge_cost_small hn hm hN hx
  · exact edge_cost_large hn hm hN hx

theorem below_exact (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime)
    (hx : 8*m*(N-m+1) < N^2+3*N) {f : Table} (hf : Signed N f) (hd : Divisible N m f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m := by
  obtain ⟨A,ha,he,hr⟩ := upper_bound hf hd (by omega) hp (by omega) 2
  rw [show volume N 2 = N+1 by simp [volume,sum_range_succ,add_comm]] at hr
  exact ⟨A,ha,he,hr.trans_lt (edge_cost_below_gap hm hN hx)⟩

theorem above_exact (hm : 1 ≤ m) (hN : 4*m ≤ N) (hx : N^2+3*N ≤ 8*m*(N-m+1)) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A := by
  obtain ⟨f,hf,hi,hl⟩ := lower_bound hm hN
  refine ⟨f,hf,hi,fun A h => lt_of_lt_of_le ?_ (hl A h)⟩
  have := gap_at_most_edge hm hN hx
  omega

/-- The comparison for the least budget has no undecided integer. -/
theorem exact_crossing (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ∃ r : ℕ, IsLeast {r | Budget N m r} r ∧
      (r < gap N m ↔ 8*m*(N-m+1) < N^2+3*N) ∧
      (gap N m < r ↔ N^2+3*N ≤ 8*m*(N-m+1)) := by
  obtain ⟨r,hr,hl,hu⟩ := threshold_bounds (by omega) hp hN
  refine ⟨r,hr,?_⟩
  rcases lt_or_ge (8*m*(N-m+1)) (N^2+3*N) with hx|hx
  · have := hu.trans_lt (edge_cost_below_gap hm hN hx)
    omega
  · have := gap_at_most_edge (by omega) hN hx
    omega

/-- Only admissible triples are used in the common-divisor condition. -/
theorem common_congr {f g : Table} (h : matrix N f = matrix N g) (m : ℕ) (d : ℤ) :
    Common N m f d ↔ Common N m g d := by
  have lineEq (a b u : ℕ) (ha : a ≤ N) (hb : b ≤ N) (hu : u+m ≤ width N a b) :
      contrast m (fun i => line N f a b (u+i)) =
        contrast m (fun i => line N g a b (u+i)) := by
    unfold contrast
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have hl : base N a b ≤ min a b := by unfold base; omega
    dsimp only [line]
    rw [table_unique h ha hb (by omega : base N a b ≤ base N a b+(u+i))
      (by unfold width at hu; omega)]
  constructor
  · intro hf a ha b hb u hu
    rw [← lineEq a b u ha hb hu]
    exact hf a ha b hb u hu
  · intro hg a ha b hb u hu
    rw [lineEq a b u ha hb hu]
    exact hg a ha b hb u hu

theorem maximal_iff_common {f : Table} (hs : Signed N f) :
    Maximal N m f ↔ ∀ d : ℤ, Common N m f d ↔ d ∣ (2 : ℤ)^m := by
  refine ⟨fun h d => maximal_gcd h d, fun h => ⟨hs,?_,?_⟩⟩
  · exact (h (2^m)).mpr (dvd_refl _)
  · by_contra! hzero
    have hz : Common N m f 0 := by
      intro a ha b hb u hu
      rw [hzero a ha b hb u hu]
    have hne : (2 : ℤ)^m ≠ 0 := by positivity
    exact hne (zero_dvd_iff.mp ((h 0).mp hz))

/-- A matrix formulation using the positive gcd through all common divisors. -/
def MatrixBudget (N m r : ℕ) : Prop :=
  ∀ Y : Mat N, Invariant Y → (∀ X Z, Sign (Y X Z)) →
    (∀ f : Table, matrix N f = Y → ∀ d : ℤ, Common N m f d ↔ d ∣ (2 : ℤ)^m) →
      ∃ A : Mat N, Invariant A ∧ Matches 2 A Y ∧ qrank A ≤ r

theorem matrix_budget_iff (N m r : ℕ) : MatrixBudget N m r ↔ Budget N m r := by
  constructor
  · intro h f hf
    apply h _ (matrix_invariant _ _) (signed_entries hf.1)
    intro g hg d
    exact (common_congr hg m d).trans (maximal_gcd hf d)
  · intro h Y hi hs hc
    obtain ⟨f,hf,rfl⟩ := (invariant_iff_table Y).mp ⟨hi,hs⟩
    exact h f ((maximal_iff_common hf).mpr (hc f rfl))

theorem matrix_exact_crossing (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ∃ r : ℕ, IsLeast {r | MatrixBudget N m r} r ∧
      (r < gap N m ↔ 8*m*(N-m+1) < N^2+3*N) ∧
      (gap N m < r ↔ N^2+3*N ≤ 8*m*(N-m+1)) := by
  simp_rw [matrix_budget_iff]
  exact exact_crossing hm hN hp

end SignMatrixThresholds
