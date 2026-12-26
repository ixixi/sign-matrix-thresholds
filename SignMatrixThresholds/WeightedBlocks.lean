module

public import SignMatrixThresholds.HarmonicBlocks

/-! A simultaneous rescaling converts all changes of basis to scalar triangular sums. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
noncomputable section
variable {N i j k : ℕ}

def weighted (C : Coeff N) (i : ℕ) : Square N :=
  of fun a b => (a.val.choose i : ℚ) * C i a b * b.val.choose i

def ratio (N j i : ℕ) : ℚ :=
  ((i.choose j : ℚ)^2) / (N-2*j).choose (i-j)

def spectral (C : Coeff N) (j : ℕ) : Square N :=
  ∑ i ∈ Ico j (N/2+1), ratio N j i • weighted C i

theorem weighted_support {C : Coeff N} (hc : Bounded C) : Bounded (weighted C) := by
  intro i a b h
  apply hc i a b
  intro hz
  simp [weighted,hz] at h

theorem spectral_support {C : Coeff N} (hc : Bounded C) : Bounded (spectral C) := by
  intro j a b h
  by_contra hn
  apply h
  rw [spectral,Matrix.sum_apply]
  refine sum_eq_zero fun i hi => ?_
  have hz : weighted C i a b = 0 := by
    by_contra h'
    have he := weighted_support hc i a b h'
    have := mem_Ico.mp hi
    unfold onLayer at *
    omega
  rw [Matrix.smul_apply,hz,smul_zero]

private theorem ratio_entry {a b : ℕ} (hi : j ≤ i)
    (ha : onLayer N i a) (hb : onLayer N i b) (x : ℚ) :
    ratio N j i * (a.choose i * x * b.choose i) =
    a.choose j * (x * (N-i-j).choose (N-b-j) * (a-j).choose (i-j)) *
      ((b.choose j : ℚ) / (N-2*j).choose (b-j)) := by
  unfold onLayer at ha hb
  have he : (N-2*j).choose (b-j) * (b-j).choose (i-j) =
      (N-2*j).choose (i-j) * (N-i-j).choose (N-b-j) := by
    rw [Nat.choose_mul (by omega), show N-2*j-(i-j)=N-i-j by omega,
      Nat.choose_symm_of_eq_add (show N-i-j = b-j-(i-j)+(N-b-j) by omega)]
  have e : ((N-2*j).choose (b-j) : ℚ) * (b-j).choose (i-j) =
      (N-2*j).choose (i-j) * ((N-i-j).choose (N-b-j) : ℚ) := by exact_mod_cast he
  have hc : ((N-2*j).choose (i-j) : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (by omega : i-j ≤ N-2*j)).ne'
  have hd : ((N-2*j).choose (b-j) : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (by omega : b-j ≤ N-2*j)).ne'
  have hh (t : ℕ) : (t.choose j : ℚ) * (t-j).choose (i-j) =
      t.choose i * (i.choose j : ℚ) := by exact_mod_cast (Nat.choose_mul hi).symm
  unfold ratio
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_eq_div_iff hc hd]
  calc
    _ = ((a.choose i : ℚ) * i.choose j) * x *
        ((b.choose i : ℚ) * i.choose j) * (N-2*j).choose (b-j) := by ring
    _ = ((a.choose i : ℚ) * i.choose j) * x * b.choose j *
        ((N-2*j).choose (b-j) * ((b-j).choose (i-j) : ℚ)) := by rw [← hh b];ring
    _ = _ := by rw [e,← hh a];ring

theorem scaled_rank {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A B : Matrix I J ℚ) (l : I → ℚ) (r : J → ℚ)
    (he : ∀ i j, B i j = l i * A i j * r j)
    (hn : ∀ i j, A i j ≠ 0 → l i ≠ 0 ∧ r j ≠ 0) : A.rank = B.rank := by
  have leq (M T : Matrix I J ℚ) (u : I → ℚ) (v : J → ℚ)
      (h : ∀ i j, T i j = u i * M i j * v j) : T.rank ≤ M.rank := by
    have ht : T = diagonal u * M * diagonal v := by
      ext i j
      rw [mul_diagonal,diagonal_mul,h]
    rw [ht]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine le_antisymm (leq B A (fun i => (l i)⁻¹) (fun j => (r j)⁻¹) ?_) (leq A B l r he)
  intro i j
  rw [he]
  by_cases hz : A i j = 0
  · simp [hz]
  obtain ⟨h₁,h₂⟩ := hn i j hz
  rw [← mul_assoc,inv_mul_cancel_left₀ h₁,mul_inv_cancel_right₀ h₂]

theorem weighted_rank {C : Coeff N} (hc : Bounded C) (j : ℕ) :
    (weighted C j).rank = (C j).rank := by
  symm
  refine scaled_rank _ _ (fun a => a.val.choose j) (fun b => b.val.choose j)
    (fun _ _ => rfl) ?_
  intro a b h
  obtain ⟨ha,hb⟩ := hc _ _ _ h
  exact ⟨by exact_mod_cast (Nat.choose_pos ha.1).ne',by exact_mod_cast (Nat.choose_pos hb.1).ne'⟩

theorem spectral_rank {C : Coeff N} (hc : Bounded C) (j : ℕ) :
    (rawBlock C j).rank = (spectral C j).rank := by
  refine scaled_rank _ _ (fun a => a.val.choose j)
    (fun b => (b.val.choose j : ℚ) / (N-2*j).choose (b.val-j)) ?_ ?_
  · intro a b
    rw [spectral,Matrix.sum_apply,rawBlock,of_apply,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : C i a b = 0
    · simp [weighted,h]
    obtain ⟨ha,hb⟩ := hc _ _ _ h
    exact ratio_entry (mem_Ico.mp hi).1 ha hb _
  intro a b h
  obtain ⟨ha,hb⟩ : onLayer N j a ∧ onLayer N j b :=
    of_not_not fun hn => h (raw_support hc j a b hn)
  refine ⟨by exact_mod_cast (Nat.choose_pos ha.1).ne',div_ne_zero
    (by exact_mod_cast (Nat.choose_pos hb.1).ne') ?_⟩
  unfold onLayer at hb
  exact_mod_cast (Nat.choose_pos (by omega : b.val-j ≤ N-2*j)).ne'

theorem spectral_formula {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N} (hc : Represents A C) :
    A.rank = ∑ j ∈ range (N/2+1), mult N j * (spectral C j).rank := by
  rw [harmonic_rank hc]
  simp_rw [spectral_rank hc.1]

theorem spectral_step (C : Coeff N) (hj : 2*j ≤ N) :
    spectral C j = weighted C j + ∑ i ∈ Ico (j+1) (N/2+1), ratio N j i • weighted C i := by
  rw [spectral,Finset.sum_eq_sum_Ico_succ_bot (by omega : j < N/2+1)]
  simp [ratio]


theorem rank_combination (C : Coeff N) (j : ℕ) (p : ℕ → ℚ) :
    (∑ i ∈ Ico j (N/2+1), p i • weighted C i).rank ≤
      ∑ i ∈ Ico j (N/2+1), (spectral C i).rank := by
  by_cases hj : j < N/2+1
  swap
  · simp [Ico_eq_empty_of_le (le_of_not_gt hj)]
  generalize hr : N/2+1-j = r
  induction r using Nat.strong_induction_on generalizing j p with
  | h r ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot hj,Finset.sum_eq_sum_Ico_succ_bot hj]
    have he : p j • weighted C j + ∑ i ∈ Ico (j+1) (N/2+1), p i • weighted C i =
        p j • spectral C j + ∑ i ∈ Ico (j+1) (N/2+1),
          (p i-p j*ratio N j i) • weighted C i := by
      rw [spectral_step C (by omega),smul_add,Finset.smul_sum]
      simp_rw [sub_smul,smul_smul]
      rw [sum_sub_distrib]
      abel
    rw [he]
    apply (rank_add_le _ _).trans
    apply Nat.add_le_add
    · have hu : p j • spectral C j = (p j • (1 : Square N)) * spectral C j := by
        rw [Matrix.smul_mul,Matrix.one_mul]
      rw [hu]
      exact rank_mul_le_right _ _
    by_cases hk : j+1 < N/2+1
    · exact ih _ (by omega : N/2+1-(j+1) < r) (j+1) (fun i => p i - p j * ratio N j i) hk rfl
    simp [Ico_eq_empty_of_le (le_of_not_gt hk)]


def meanBlock (C : Coeff N) : Square N := weighted C 0 + ratio N 0 1 • weighted C 1

theorem mean_entry (C : Coeff N) (a b : Weight N) :
    meanBlock C a b = C 0 a b + (a.val : ℚ) * C 1 a b * b.val / N := by
  simp [meanBlock,weighted,ratio]
  ring

theorem mean_step (C : Coeff N) (hN : 2 ≤ N) :
    spectral C 0 = meanBlock C +
      ∑ i ∈ Ico 2 (N/2+1), ratio N 0 i • weighted C i := by
  rw [spectral_step C (by omega),sum_eq_sum_Ico_succ_bot (by omega : 1 < N/2+1),meanBlock,add_assoc]

theorem truncation_losses {C : Coeff N} (hc : Bounded C) (hN : 2 ≤ N) :
    (meanBlock C).rank ≤ (spectral C 0).rank +
      (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) ∧
    (C 1).rank ≤ (spectral C 1).rank + (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) := by
  have hh (j : ℕ) (M : Square N) (h : spectral C j = M +
      ∑ i ∈ Ico 2 (N/2+1), ratio N j i • weighted C i) :
      M.rank ≤ (spectral C j).rank + (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) := by
    have he : M = spectral C j +
        ∑ i ∈ Ico 2 (N/2+1), (-ratio N j i) • weighted C i := by
      rw [h]
      simp_rw [neg_smul,sum_neg_distrib]
      abel
    rw [he]
    exact (rank_add_le _ _).trans
      (Nat.add_le_add le_rfl (rank_combination C 2 (fun i => -ratio N j i)))
  rw [← weighted_rank hc]
  exact ⟨hh 0 _ (mean_step C hN),hh 1 _ (spectral_step C hN)⟩

theorem rank_split {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N} (hc : Represents A C)
    (hN : 2 ≤ N) :
    A.rank = (spectral C 0).rank + (N-1)*(spectral C 1).rank +
      ∑ i ∈ Ico 2 (N/2+1), mult N i * (spectral C i).rank := by
  rw [spectral_formula hc,show range (N/2+1) = Ico 0 (N/2+1) by ext x;simp, sum_eq_sum_Ico_succ_bot (by omega : 0 < N/2+1),
    sum_eq_sum_Ico_succ_bot (by omega : 1 < N/2+1),← add_assoc]
  simp [mult,gap]

end
end SignMatrixThresholds
