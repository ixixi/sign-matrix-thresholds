module

public import SignMatrixThresholds.SymmetryWitness
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-! Clearing denominators in the block for weight-constant functions. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N p q n : ℕ}
private abbrev K := ZMod 2

theorem parity_zero {t : ℕ} (h : t%2 = 0) : (t : ZMod 2) = 0 := by
  rw [← ZMod.natCast_mod t 2,h,Nat.cast_zero]

theorem parity_one {t : ℕ} (h : t%2 = 1) : (t : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod t 2,h,Nat.cast_one]

private theorem num_end (h : splitLength N p q n) (hN : N%2 = 0) :
    numPart p N % 2 = 0 := by
  obtain ⟨hp,hq,he,hn,_⟩ := h
  have hd : p ∣ N := ⟨q*n,by rw [he,mul_assoc]⟩
  rw [numPart,Nat.gcd_eq_right hd,he,mul_assoc,Nat.mul_div_cancel_left _ hp]
  have hv : q%2 = 0 := by
    by_contra hh
    have h₁ : q%2 = 1 := by omega
    have h₂ : p%2 = 1 := by omega
    rw [he,Nat.mul_mod,Nat.mul_mod p q,h₁,h₂,hn] at hN
    omega
  rw [Nat.mul_mod,hv]
  simp

private def pivot (N : ℕ) (a b : Weight N) : K :=
  if N=4 ∧ a.val = 1 ∧ b.val=1 then 0
  else if N=4 ∧ ((a.val=1 ∧ b.val=2) ∨ (a.val=2 ∧ b.val=1)) then 1
  else if a=b then 1 else 0

private theorem pivot_entry (h : splitLength N p q n) (hN : N%2 = 0)
    (a b : Weight N) (ha : a ≠ 0) :
    (n:K) * denPart p a * denPart q b * intercept p a b +
        (numPart p a : K) * numPart q b * slope N a b = pivot N a b := by
  have h₁ : a.val ≠ 0 := fun e => ha (Fin.ext e)
  rw [parity_one h.2.2.2.1,one_mul]
  by_cases he : N = 4
  · subst N
    obtain ⟨rfl,rfl⟩ := h.2.2.2.2 rfl
    revert ha
    fin_cases a <;> fin_cases b <;> decide
  by_cases hab : a = b
  · subst b
    obtain ⟨hx,hy⟩ := balanced_parity h.1 h.2.1 a
    by_cases ht : numPart p a % 2 = 0
    · obtain ⟨hl,hr⟩ := hx ht
      simp [intercept,ht,parity_one hl,parity_one hr,parity_zero ht,show 0<a.val by omega,pivot,he]
    have hu : numPart p a % 2 = 1 := by omega
    have hv : a.val < N := by
      have hn : a.val ≠ N := fun e => ht (by rw [e,num_end h hN])
      omega
    simp [intercept,ht,parity_one hu,parity_one (hy hu),show 0<a.val by omega,pivot,he,slope,hv]
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  simp [intercept,pivot,he,hab,hne,slope]

private def reduced (N q : ℕ) : Matrix (Weight N) (Weight N) K :=
  of fun a b => if a = 0 then denPart q b else pivot N a b

private theorem reduced_unit (h : splitLength N p q n) :
    ∃ R, reduced N q * R = 1 := by
  have hq : 0 < q := by have := h.1;have := h.2.1;omega
  have hd : denPart q 0 = 1 := by simp [denPart,Nat.div_self hq]
  by_cases he : N = 4
  · subst N
    obtain ⟨_,rfl⟩ := h.2.2.2.2 rfl
    refine ⟨(reduced 4 2)^5,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  refine ⟨reduced N q,?_⟩
  ext a b
  have ht (c : Weight N) (hc : c ≠ 0) (d : Weight N) :
      reduced N q c d = if c=d then 1 else 0 := by simp [reduced,pivot,hc,he]
  by_cases ha : a = 0
  · subst a
    rw [mul_apply,← add_sum_erase _ _ (mem_univ 0)]
    have hx : ∑ c ∈ univ.erase (0 : Weight N), reduced N q 0 c * reduced N q c b =
        if b ≠ 0 then reduced N q 0 b else 0 := by
      by_cases hb : b = 0
      · subst b
        rw [ite_eq_right (not_not.mpr rfl)]
        exact sum_eq_zero fun c hc => by rw [ht _ (mem_erase.mp hc).1,ite_eq_right (mem_erase.mp hc).1,mul_zero]
      rw [ite_eq_left hb,sum_eq_single_of_mem b (by simp [hb])]
      · rw [ht b hb,ite_eq_left rfl,mul_one]
      intro c hc hcb
      rw [ht _ (mem_erase.mp hc).1,ite_eq_right hcb,mul_zero]
    rw [hx,one_apply]
    by_cases hb : b = 0
    · subst b
      simp [reduced,hd]
    simp [reduced,hd,hb,Ne.symm hb,← two_mul,show (2:K)=0 by decide]
  rw [mul_apply,sum_eq_single_of_mem a (mem_univ _)]
  · rw [ht _ ha,ht _ ha,ite_eq_left rfl,one_mul,one_apply]
  intro c _ hca
  rw [ht _ ha,ite_eq_right hca.symm,zero_mul]

private theorem weighted_eq (h : splitLength N p q n) (hN : 0 < N)
    (C : ZCoeff N) (a b : Weight N) :
    (n:ℚ) * denPart p a * meanBlock (rational C) a b * denPart q b =
      (n:ℚ) * denPart p a * denPart q b * C 0 a b +
      (numPart p a : ℚ) * numPart q b * C 1 a b := by
  have hq : 0 < q := by have := h.2.1;have := h.1;omega
  have hp' : (numPart p a : ℚ) * p = denPart p a * (a.val:ℚ) := by
    exact_mod_cast (parts h.1 a).2.1
  have hq' : (numPart q b : ℚ) * q = denPart q b * (b.val:ℚ) := by
    exact_mod_cast (parts hq b).2.1
  have hn : (N:ℚ) = (p:ℚ)*q*n := by exact_mod_cast h.2.2.1
  have hn' : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mean_entry]
  simp only [rational,map_apply]
  field_simp
  rw [hn]
  linear_combination
    -(n:ℚ) * (numPart q b : ℚ) * q * C 1 a b * hp' -
    (n:ℚ) * denPart p a * a.val * C 1 a b * hq'

theorem mean_full (hN : 4 ≤ N) (hn : N%2 = 0) (h : splitLength N p q n)
    {C : ZCoeff N} (hP : ∀ a b, 4 ∣ C 0 a b - levelP N p a b)
    (hQ : ∀ a b, 4 ∣ C 1 a b - levelQ N a b) :
    N+1 ≤ (meanBlock (rational C)).rank := by
  choose U hu using hP
  choose V hv using hQ
  let T : ZSquare N := of fun a b =>
    if a = 0 then (n:ℤ) * denPart q b * C 0 0 b
    else (n:ℤ) * denPart p a * denPart q b *
          (2*(U a b-U 0 b)-(intercept p a b:ℤ)) +
        (numPart p a:ℤ) * numPart q b * (2*V a b-(slope N a b:ℤ))
  have hm : T.map (Int.cast : ℤ → K) = reduced N q := by
    ext a b
    by_cases ha : a = 0
    · subst a
      have h₀ := hu 0 b
      simp [levelP,intercept] at h₀
      have ht : (C 0 0 b:K) = 1 := by
        rw [show C 0 0 b = 1+2*(2*U 0 b) by omega]
        simp [show (2:K)=0 by decide]
      simp [T,reduced,ht,parity_one h.2.2.2.1]
    simp only [T,map_apply,of_apply,reduced,ite_eq_right ha,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,Int.cast_sub,Int.cast_ofNat,show (2:K)=0 by decide,
      zero_mul,zero_sub,show ∀ x : K, -x=x by decide]
    exact pivot_entry h hn a b ha
  obtain ⟨W,hw⟩ := reduced_unit h
  have hr := rank_of_compression T 1 W (by rw [hm,one_mul,hw])
  rw [Fintype.card_fin] at hr
  let F : Square N := of fun a t =>
    (if a=t then if a=0 then 1 else (2:ℚ)⁻¹ else 0) -
    (if t=0 then if a=0 then 0 else (denPart p a : ℚ)/2 else 0)
  let L : Square N := diagonal fun a => (n:ℚ) * denPart p a
  let R : Square N := diagonal fun b => (denPart q b:ℚ)
  let S := L * meanBlock (rational C) * R
  have hs (a b : Weight N) : S a b =
      (n:ℚ) * denPart p a * denPart q b * C 0 a b +
      (numPart p a : ℚ) * numPart q b * C 1 a b := by
    unfold S L R
    rw [mul_diagonal,diagonal_mul]
    exact weighted_eq h (by omega) C a b
  have h₀ (b : Weight N) : S 0 b = (n:ℚ) * denPart q b * C 0 0 b := by
    simpa [numPart,denPart,Nat.div_self h.1] using hs 0 b
  have he : T.map (Int.cast : ℤ → ℚ) = F*S := by
    ext a b
    rw [mul_apply]
    simp only [F,T,map_apply,of_apply,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
    by_cases ha : a = 0
    · simp [ha,h₀]
    rw [ite_eq_right ha,ite_eq_right ha,h₀,hs]
    have hu' (a : Weight N) : (C 0 a b:ℚ) =
        1-2*(intercept p a b:ℚ)+4*(U a b:ℚ) := by
      exact_mod_cast (show C 0 a b = 1-2*(intercept p a b:ℤ)+4*U a b by
        have hh := hu a b; simp only [levelP,of_apply] at hh;omega)
    have hv' : (C 1 a b:ℚ) = -2*(slope N a b:ℚ)+4*(V a b:ℚ) := by
      exact_mod_cast (show C 1 a b = -2*(slope N a b:ℤ)+4*V a b by
        have hh := hv a b; simp only [levelQ,of_apply] at hh;omega)
    simp only [ite_eq_right ha,hu',hv',show intercept p (0:Weight N) b = 0 by simp [intercept],
      Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_zero]
    ring
  rw [he] at hr
  exact hr.trans ((rank_mul_le_right _ _).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

end SignMatrixThresholds
