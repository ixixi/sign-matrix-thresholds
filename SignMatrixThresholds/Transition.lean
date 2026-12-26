module

public import SignMatrixThresholds.Lower

/-! Finite thresholds at the gap between consecutive binomial coefficients. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset

variable {N m : ℕ}

/-- The gap between levels m and m-1, used only at positive m up to the middle layer. -/
def gap (N m : ℕ) := N.choose m - N.choose (m-1)

theorem volume_estimate (hN : 4*m ≤ N) :
    (N-2*m+2) * volume N m ≤ m * N.choose m ∧
    m * N.choose m ≤ (N-2*m+3) * volume N m := by
  induction m with
  | zero => simp [volume]
  | succ m ih =>
    obtain ⟨hu,hl⟩ := ih (by omega)
    have h₁ : N-2*m + 2 ≥ 2*m := by omega
    have ht : 2 * volume N m ≤ N.choose m := by
      by_cases hm : m = 0
      · simp [hm,volume]
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
      nlinarith [Nat.mul_le_mul_right (volume N m) h₁]
    have hv : volume N (m+1) = volume N m + N.choose m := sum_range_succ _ _
    rw [hv, mul_comm (m+1), Nat.choose_succ_right_eq,
        show N-m = (N-2*m)+m by omega,
        show N-2*(m+1)+2 = N-2*m by omega,
        show N-2*(m+1)+3 = N-2*m+1 by omega]
    constructor <;> nlinarith

theorem gap_identity (hm : 0 < m) (hN : 4*m ≤ N) :
    (N-m+1) * gap N m = (N-2*m+1) * N.choose m := by
  have h₁ := Nat.choose_succ_right_eq N (m-1)
  rw [Nat.sub_add_cancel hm,show N-(m-1) = N-m+1 by omega] at h₁
  have h₂ : N.choose (m-1) ≤ N.choose m := by
    simpa [Nat.sub_add_cancel hm] using
      (Nat.choose_le_succ_of_lt_half_left (show m-1 < N/2 by omega))
  have h₃ : N-m+1 = N-2*m+1+m := by omega
  have h₄ : gap N m + N.choose (m-1) = N.choose m := Nat.sub_add_cancel h₂
  rw [h₃] at h₁ ⊢
  nlinarith [congrArg (fun x => (N-2*m+1+m) * x) h₄]

theorem binomial_large (hn : 40 ≤ N) (hm : 4 ≤ m) (hN : 4*m ≤ N) :
    (N+1)^3 < N.choose m := by
  have hmono : N.choose 4 ≤ N.choose m := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  apply lt_of_lt_of_le _ hmono
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.factorial 4)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 40+k-3 = 37+k by omega, show 40+k-2 = 38+k by omega]
  linarith [Nat.zero_le (k^4),Nat.zero_le (k^3),Nat.zero_le (k^2)]

/-- The two integer comparisons before applying the respective hypotheses. -/
theorem test_expansions (N m : ℤ) :
    (N-2*m+1)*(N-2*m+2) - 4*m*(N-m+1) - (N+1) =
      N^2 - 8*m*(N-m) + 2*(N-5*m) + 1 ∧
    4*m*(N-m+1) - (N-2*m+1)*(N-2*m+3) =
      8*m*(N-m) - N^2 - 4*N + 12*m - 3 := by
  constructor <;> ring

private theorem upper_arithmetic (hN : 4*m ≤ N) (hx : 8*m*(N-m) ≤ N^2) :
    4*m*(N-m+1) + (N+1) ≤ (N-2*m+1)*(N-2*m+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 4*m+k-m = 3*m+k by omega] at hx ⊢
  rw [show 4*m+k-2*m = 2*m+k by omega]
  have hmk : m ≤ k := by
    by_contra! hh
    nlinarith [Nat.mul_lt_mul_of_pos_right hh (show 0 < m by omega),
      Nat.mul_le_mul_left k hh.le]
  linarith

private theorem lower_arithmetic (hm : 0 < m) (hN : 4*m ≤ N)
    (hx : N^2 + 4*N ≤ 8*m*(N-m)) :
    (N-2*m+1)*(N-2*m+3) ≤ 4*m*(N-m+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 4*m+k-m = 3*m+k by omega] at hx ⊢
  rw [show 4*m+k-2*m = 2*m+k by omega]
  linarith

theorem below_transition (hn : 40 ≤ N) (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime)
    (hx : 8*m*(N-m) ≤ N^2) {f : Table} (hf : Signed N f) (hd : Divisible N m f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m := by
  obtain ⟨A,ha,he,hr⟩ := upper_bound hf hd (by omega) hp (by omega) 2
  rw [show volume N 2 = N+1 by simp [volume,sum_range_succ,add_comm]] at hr
  refine ⟨A,ha,he,lt_of_le_of_lt hr ?_⟩
  let p := N-m+1
  let q := N-2*m+2
  let r := N-2*m+1
  have hg : p * gap N m = r * N.choose m := gap_identity (by omega) hN
  have h₁ : q * volume N m ≤ m * N.choose m := (volume_estimate hN).1
  have h₂ : 4*m*p + (N+1) ≤ r*q := upper_arithmetic hN hx
  have hw : p*q*r*(N+1) < (N+1)*N.choose m := by
    have h₃ : p*q*r ≤ (N+1)^3 := by
      rw [show (N+1)^3 = (N+1)*(N+1)*(N+1) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold p; omega) (by unfold q; omega))
        (by unfold r; omega)
    rw [mul_comm (N+1)]
    exact Nat.mul_lt_mul_of_pos_right (h₃.trans_lt (binomial_large hn hm hN)) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := q*p)
  change q*p*(4*volume N m+r*(N+1)) < _
  rw [mul_assoc q p, mul_assoc q p, hg]
  linarith [Nat.mul_le_mul_left (4*p) h₁, Nat.mul_le_mul_right (N.choose m) h₂]

theorem above_transition (hm : 0 < m) (hN : 4*m ≤ N) (hx : N^2+4*N ≤ 8*m*(N-m)) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A := by
  obtain ⟨f,hf,hi,hl⟩ := lower_bound hm hN
  refine ⟨f,hf,hi,fun A h => lt_of_lt_of_le ?_ (hl A h)⟩
  suffices gap N m ≤ 4 * volume N m by omega
  let p := N-m+1
  let q := N-2*m+3
  let r := N-2*m+1
  have hg : p * gap N m = r * N.choose m := gap_identity hm hN
  have h₁ : m * N.choose m ≤ q * volume N m := (volume_estimate hN).2
  have h₂ : r*q ≤ 4*m*p := lower_arithmetic hm hN hx
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q*p by unfold p q; positivity)
  rw [mul_assoc q p, hg]
  linarith [Nat.mul_le_mul_left (4*p) h₁, Nat.mul_le_mul_right (N.choose m) h₂]

theorem window_unique {k : ℕ} (hm : 4*m ≤ N) (hk : 4*k ≤ N)
    (hm₁ : N^2 < 8*m*(N-m)) (hm₂ : 8*m*(N-m) < N^2+4*N)
    (hk₁ : N^2 < 8*k*(N-k)) (hk₂ : 8*k*(N-k) < N^2+4*N) : m = k := by
  have step (u v : ℕ) (h : u < v) (hv : 4*v ≤ N) :
      8*u*(N-u)+4*N ≤ 8*v*(N-v) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
    rw [show N-u = 3*u + 4*(1+d)+t by omega,show N-v = 3*v+t by omega, ht, hd]
    linarith [Nat.zero_le (d^2),Nat.zero_le (d*u),Nat.zero_le (d*t)]
  rcases lt_trichotomy m k with h|h|h
  · linarith [step _ _ h hk]
  · exact h
  · linarith [step _ _ h hm]

end SignMatrixThresholds
