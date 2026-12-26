module

public import SignMatrixThresholds.WeightedBlocks

/-! Rank of a truncation to the constant and linear binomial coefficients. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
noncomputable section

variable {N j : ℕ}

private theorem mult_pascal (hj : 2 ≤ j) (hn : 2*j ≤ N) :
    mult (N+1) j = mult N j + mult N (j-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 2 k] at *
  have ha := gap_add_previous (m := k+2) (by omega) hn
  have hb := gap_add_previous (N := N) (m := k+1) (by omega) (by omega)
  have hc := gap_add_previous (N := N+1) (m := k+2) (by omega) (by omega)
  simp only [show k+2-1=k+1 by omega,Nat.add_sub_cancel,Nat.choose_succ_succ] at ha hb hc
  change gap (N+1) (k+2) + (N.choose k + N.choose (k+1)) = N.choose (k+1) + N.choose (k+2) at hc
  simp only [show k+2-1=k+1 by omega,mult,Nat.succ_ne_zero,ite_false]
  omega

private theorem mult_middle (hj : 2 ≤ j) (hn : 2*j = N+1) :
    mult (N+1) j = mult N (j-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 2 k] at *
  have hb := gap_add_previous (N := N) (m := k+1) (by omega) (by omega)
  have hc := gap_add_previous (N := N+1) (m := k+2) (by omega) hn.le
  have he : N.choose (k+2) = N.choose (k+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  simp only [show k+2-1=k+1 by omega,Nat.add_sub_cancel,Nat.choose_succ_succ] at hb hc
  change gap (N+1) (k+2) + (N.choose k + N.choose (k+1)) = N.choose (k+1) + N.choose (k+2) at hc
  simp only [show k+2-1=k+1 by omega,mult,Nat.succ_ne_zero,ite_false]
  omega

theorem high_mult (hN : 8 ≤ N) (hj : 2 ≤ j) (hn : 2*j ≤ N) :
    N ≤ mult N j := by
  suffices h : N + N%2 ≤ mult N j by omega
  induction N, hN using Nat.le_induction generalizing j with
  | base =>
    have : j ≤ 4 := by omega
    interval_cases j <;> decide
  | succ n hn' ih =>
    rcases lt_or_eq_of_le hn with h|h
    · rw [mult_pascal hj (by omega)]
      have ha := ih hj (by omega)
      rcases eq_or_lt_of_le hj with h|h
      · subst j
        simp [mult,gap] at ha ⊢
        omega
      have hb := ih (j := j-1) (by omega) (by omega)
      omega
    rw [mult_middle hj h]
    exact (show n+1+(n+1)%2 ≤ n+n%2 by omega).trans (ih (by omega) (by omega))

def linearPart (C : Coeff N) : Coeff N := fun i => if i < 2 then C i else 0

def affineMatrix (C : Coeff N) : Matrix (Word N) (Word N) ℚ :=
  of fun X Y =>
    let a : Weight N := ⟨X.card,Nat.lt_succ_of_le (weight_le X)⟩
    let b : Weight N := ⟨Y.card,Nat.lt_succ_of_le (weight_le Y)⟩
    C 0 a b + C 1 a b * (X ∩ Y).card

theorem affine_rep {C : Coeff N} (hc : Bounded C) (hN : 2 ≤ N) :
    Represents (affineMatrix C) (linearPart C) := by
  constructor
  · intro i a b h
    by_cases hi : i < 2
    · exact hc i a b (by simpa [linearPart,hi] using h)
    simp [linearPart,hi] at h
  intro a b X Y
  rw [← sum_subset (range_mono (by omega : 2 ≤ N/2+1)) (by
    intro i _ hi
    simp only [mem_range] at hi
    simp [linearPart,hi])]
  have hx : (⟨X.val.card,Nat.lt_succ_of_le (weight_le X.val)⟩ : Weight N) = a := Fin.ext X.property
  have hy : (⟨Y.val.card,Nat.lt_succ_of_le (weight_le Y.val)⟩ : Weight N) = b := Fin.ext Y.property
  simp [sum_range_succ,linearPart,affineMatrix,hx,hy]

theorem affine_formula {C : Coeff N} (hc : Bounded C) (hN : 2 ≤ N) :
    (affineMatrix C).rank = (meanBlock C).rank + (N-1)*(C 1).rank := by
  have hz (j : ℕ) (hj : 2 ≤ j) : weighted (linearPart C) j = 0 := by
    ext a b
    simp [weighted,linearPart,show ¬j < 2 by omega]
  have hz' (j : ℕ) (p : ℕ → ℚ) (hj : 2 ≤ j) :
      ∑ i ∈ Ico j (N/2+1), p i • weighted (linearPart C) i = 0 := by
    exact sum_eq_zero fun i hi => by rw [hz i (hj.trans (mem_Ico.mp hi).1),smul_zero]
  have hm : meanBlock (linearPart C) = meanBlock C := by
    ext a b
    simp [mean_entry,linearPart]
  rw [rank_split (affine_rep hc hN) hN,mean_step _ hN,hz' _ _ le_rfl,add_zero,hm,
    spectral_step _ hN,hz' _ _ (by omega),add_zero,weighted_rank (affine_rep hc hN).1,
    show linearPart C 1 = C 1 from rfl]
  have hh : ∑ i ∈ Ico 2 (N/2+1), mult N i * (spectral (linearPart C) i).rank = 0 :=
    sum_eq_zero fun i hi => by rw [spectral,hz' _ _ (mem_Ico.mp hi).1,rank_zero,mul_zero]
  rw [hh,add_zero]

theorem truncation_rank {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N} (hc : Represents A C)
    (hN : 8 ≤ N) :
    (affineMatrix C).rank +
      (∑ i ∈ Ico 2 (N/2+1), (mult N i-N) * (spectral C i).rank) ≤ A.rank := by
  have hn : 2 ≤ N := by omega
  rw [rank_split hc hn,affine_formula hc.1 hn]
  obtain ⟨h₁,h₂⟩ := truncation_losses hc.1 hn
  have hs : ∑ i ∈ Ico 2 (N/2+1), mult N i * (spectral C i).rank =
      N * (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) +
        ∑ i ∈ Ico 2 (N/2+1), (mult N i-N) * (spectral C i).rank := by
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    rw [← add_mul,Nat.add_sub_of_le (high_mult hN ha (by omega))]
  rw [hs]
  have h₄ := Nat.mul_le_mul_left (N-1) h₂
  rw [mul_add] at h₄
  have he : (N-1) * (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) +
      (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) =
      N * (∑ i ∈ Ico 2 (N/2+1), (spectral C i).rank) := by rw [← Nat.succ_mul];congr;omega
  omega

end
end SignMatrixThresholds
