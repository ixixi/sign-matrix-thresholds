module

public import SignMatrixThresholds.SlopeRank

/-! At lengths four and six the only possibly underpriced harmonic degree is central. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N j : ℕ}

theorem central_support {C : Coeff N} (hc : Bounded C) (h : N = 2*j)
    (a b : Weight N) (ht : C j a b ≠ 0) : a.val = j ∧ b.val = j := by
  have hh := hc _ _ _ ht
  unfold onLayer at hh
  omega

theorem central_rank {C : Coeff N} (hc : Bounded C) (h : N = 2*j) :
    (C j).rank ≤ 1 := by
  let a : Weight N := ⟨j,by omega⟩
  refine (rank_le_card_of_support_subset _ {a} ?_).trans (card_singleton a).le
  rw [Function.support_subset_iff']
  intro b hb
  funext c
  exact of_not_not fun hh => hb (mem_singleton.mpr (Fin.ext (central_support hc h b c hh).1))

theorem central_weighted {C : Coeff N} (hc : Bounded C) (h : N = 2*j) :
    weighted C j = C j := by
  ext a b
  by_cases ht : C j a b = 0
  · simp [weighted,ht]
  obtain ⟨ha,hb⟩ := central_support hc h a b ht
  simp [weighted,ha,hb]

private theorem slope_updated {C : ZCoeff N} (hN : 4 ≤ N)
    (hc : Bounded (rational C)) (h : N = 2*j) (W : ZSquare N) (z t : ℚ)
    (he : ∀ a b, (W a b:ℚ) = z * ((C 1 a b:ℚ) + t / (j:ℚ)^2 * C j a b))
    (hw : ∀ a b, 4 ∣ W a b - levelQ N a b ∨
      (N = 4 ∧ a.val = 2 ∧ b.val = 2 ∧ 2 ∣ W a b)) :
    N-1 ≤ (weighted (rational C) 1 + t • weighted (rational C) j).rank := by
  let B : Square N := of fun a b => (C 1 a b:ℚ) + t / (j:ℚ)^2 * C j a b
  apply (slope_rank hN B W z he hw).trans
  apply le_of_eq
  apply scaled_rank _ _ (fun a => (a.val:ℚ)) (fun b => (b.val:ℚ))
  · intro a b
    rw [central_weighted hc h]
    simp only [weighted,of_apply,rational,map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Nat.choose_one_right,B]
    by_cases ht : C j a b = 0
    · simp [ht]
    obtain ⟨ha,hb⟩ := central_support hc h a b (by simpa [rational] using ht)
    have hj : (j:ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    rw [ha,hb]
    field_simp
  intro a b hh
  have hu : 0 < a.val ∧ 0 < b.val := by
    by_contra hn
    have hz (k : ℕ) (hk : 0 < k) : C k a b = 0 := by
      by_contra he'
      have := hc k a b (by simpa [rational] using he')
      unfold onLayer at this
      omega
    simp [B,hz 1 (by omega),hz j (by omega)] at hh
  exact ⟨by exact_mod_cast hu.1.ne',by exact_mod_cast hu.2.ne'⟩

private theorem four_slope {C : ZCoeff 4}
    (hc : Bounded (rational C)) (hq : ∀ a b, 4 ∣ C 1 a b - levelQ 4 a b)
    (ht : ∀ a b, 4 ∣ C 2 a b) : 3 ≤ (spectral (rational C) 1).rank := by
  let W : ZSquare 4 := of fun a b => C 1 a b + C 2 a b / 2
  have he : spectral (rational C) 1 = weighted (rational C) 1 +
      (2:ℚ) • weighted (rational C) 2 := by
    rw [spectral_step _ (by decide),show 4/2+1=2+1 from rfl,show Ico 2 (2+1)={2} by decide,sum_singleton]
    norm_num [ratio,Nat.choose]
  rw [he]
  apply slope_updated (by decide) hc (j := 2) rfl W 1
  · intro a b
    have hd : 2 ∣ C 2 a b := (by decide : 2 ∣ (4:ℤ)).trans (ht a b)
    simp only [W,of_apply,Int.cast_add,Int.cast_div_charZero hd,Int.cast_ofNat,Nat.cast_ofNat]
    ring
  intro a b
  by_cases h : C 2 a b = 0
  · left
    simpa [W,h] using hq a b
  obtain ⟨ha,hb⟩ := central_support hc (j := 2) rfl a b (by simpa [rational] using h)
  refine Or.inr ⟨rfl,ha,hb,?_⟩
  have hh := hq a b
  have hd := ht a b
  simp only [levelQ,of_apply] at hh
  simp only [W,of_apply]
  omega

private theorem six_slope {C : ZCoeff 6}
    (hc : Bounded (rational C)) (hq : ∀ a b, 4 ∣ C 1 a b - levelQ 6 a b)
    (ht : ∀ a b, 4 ∣ C 3 a b) (h₂ : spectral (rational C) 2 = 0) :
    5 ≤ (spectral (rational C) 1).rank := by
  let W : ZSquare 6 := of fun a b => 3 * C 1 a b - C 3 a b
  rw [spectral_step _ (by decide),show 6/2+1=3+1 from rfl,show Ico 3 (3+1)={3} by decide,sum_singleton] at h₂
  have he : spectral (rational C) 1 = weighted (rational C) 1 +
      (-3:ℚ) • weighted (rational C) 3 := by
    rw [spectral_step _ (by decide),sum_eq_sum_Ico_succ_bot (by decide : 2 < 6/2+1),
      show 6/2+1=3+1 from rfl,show Ico 3 (3+1)={3} by decide,sum_singleton]
    ext a b
    have hh := congrArg (fun M : Square 6 => M a b) h₂
    norm_num [ratio,Nat.choose,Matrix.smul_apply] at hh ⊢
    linarith
  rw [he]
  apply slope_updated (by decide) hc (j := 3) rfl W 3
  · intro a b
    simp only [W,of_apply,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat]
    ring
  intro a b
  left
  have hh := hq a b
  have hd := ht a b
  simp only [W,levelQ,of_apply] at hh ⊢
  omega


theorem high_pos {i : ℕ} {C : Coeff N} (h : spectral C i ≠ 0) :
    0 < (spectral C i).rank := by
  by_contra! hh
  obtain ⟨L,R,he⟩ := rank_factor (spectral C i)
  have : IsEmpty (Fin (spectral C i).rank) :=
    ⟨fun j => (Nat.not_lt_of_ge hh) (Nat.zero_le j.val |>.trans_lt j.isLt)⟩
  apply h
  rw [← he]
  ext a b
  simp [mul_apply]

theorem invariant_forced (hN : 4 ≤ N) (hn : N%2 = 0) {p q n : ℕ} (h : splitLength N p q n)
    {A : Mat N} (hi : Invariant A) (ha : Matches 2 A (matrix N (symmetryTable N p))) :
    (N-1)*N+2 ≤ qrank A := by
  obtain ⟨C,hc,hP,hQ,ht⟩ := residue_expansion (by omega) hi (symmetry_residue ha)
  by_cases hl : 8 ≤ N
  · exact (affine_forced hN hn h hc.1 hP hQ).trans
      ((Nat.le_add_right _ _).trans (truncation_rank hc hl))
  rw [qrank,rank_split hc (by omega)]
  have hm := mean_full hN hn h hP hQ
  obtain ⟨hu,hv⟩ := truncation_losses hc.1 (by omega)
  rcases (show N=4 ∨ N=6 by omega) with rfl|rfl
  · have hs := four_slope hc.1 hQ (ht 2 (by omega))
    rw [show Ico 2 (4/2+1) = {2} by decide,sum_singleton] at hu ⊢
    rw [show mult 4 2=2 by decide]
    omega
  have hh := slope_rank hN (rational C 1) (C 1) 1 (by simp [rational])
    (fun a b => Or.inl (hQ a b))
  rw [show Ico 2 (6/2+1) = {2,3} by decide,sum_insert (by decide),sum_singleton] at hu hv ⊢
  rw [show mult 6 2=9 by decide,show mult 6 3=5 by decide]
  by_cases hz : spectral (rational C) 2 = 0
  · have hs := six_slope hc.1 hQ (ht 3 (by omega)) hz
    rw [hz,rank_zero] at hu
    omega
  have h₂ := high_pos hz
  have h₃ := central_rank (spectral_support hc.1) (j := 3) rfl
  omega

end SignMatrixThresholds
