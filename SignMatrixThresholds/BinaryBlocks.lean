module

public import SignMatrixThresholds.BinaryRank

/-! Two rectangular binary blocks for the third-order obstruction. -/

@[expose] public section
namespace SignMatrixThresholds.Binary
open Matrix Finset
variable {N : ℕ}

def twoSix (N : ℕ) : Matrix (Layer N 2) (Layer N 6) ℤ :=
  of fun X Y => if (X.val ∩ Y.val).card = 2 then 1 else 0

def threeSeven (N : ℕ) : Matrix (Layer N 3) (Layer N 7) ℤ :=
  of fun X Y => if (X.val ∩ Y.val).card = 1 ∨ (X.val ∩ Y.val).card = 2 then 0 else 1

theorem two_six_rank (hN : 8 ≤ N) :
    N.choose 2 ≤ ((twoSix N).map (Int.cast : ℤ → K)).rank := by
  have he : (twoSix N).map (Int.cast : ℤ → K) = (pairMatrix N)ᵀ := by
    ext X Y
    have hx : (X.val ∩ Y.val).card = 2 ↔ X.val ⊆ Y.val := by
      refine ⟨fun h => ?_,fun h => by rw [inter_eq_left.mpr h,X.property]⟩
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by rw [X.property,h]))
    simp [twoSix,pairMatrix,hx,apply_ite]
  rw [he,rank_transpose]
  exact pair_rank hN

theorem mixed_product (N : ℕ) :
    evalMatrix N 3 1 * (evalMatrix N 7 0)ᵀ = (threeSeven N).map (Int.cast : ℤ → K) := by
  ext X Y
  rw [mul_apply,Fintype.sum_sum_type]
  simp only [evalMatrix,of_apply,Sum.elim_inl,Sum.elim_inr,transpose_apply,ite_mul,one_mul,zero_mul,
    sub_zero,sub_mul,Finset.sum_sub_distrib,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h₁ : (univ.filter (fun i => i ∈ X.val ∧ i ∈ Y.val)) = X.val ∩ Y.val := by ext;simp
  have h₂ : (univ.filter fun e : Edge N => e.val ⊆ X.val ∧ e.val ⊆ Y.val).card =
      (X.val ∩ Y.val).card.choose 2 := by
    simpa [subset_inter_iff] using
      (card_between (j := 2) (X := X.val ∩ Y.val) (empty_subset _) (by simp))
  rw [h₁,h₂,show (univ.filter fun i => i ∈ Y.val) = Y.val by ext;simp,Y.property,map_apply,threeSeven,of_apply]
  have h := card_le_card (inter_subset_left (s₁ := X.val) (s₂ := Y.val))
  rw [X.property] at h
  generalize (X.val ∩ Y.val).card = u at h ⊢
  interval_cases u <;> decide

theorem degree_product (N : ℕ) : degreeMatrix N * (evalMatrix N 7 0)ᵀ = 0 := by
  ext (i|i) Y
  all_goals
   rw [mul_apply,Fintype.sum_sum_type]
  · simp only [degreeMatrix,evalMatrix,of_apply,Sum.elim_inl,Sum.elim_inr,transpose_apply,ite_mul,
      one_mul,zero_mul,sub_zero,sum_const_zero,zero_add,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,
      mul_one,Matrix.zero_apply]
    by_cases hi : i ∈ Y.val
    · have h : (univ.filter fun e : Edge N => i ∈ e.val ∧ e.val ⊆ Y.val).card = 6 := by
        simpa [Y.property,and_comm] using
          (card_between (j := 2) (X := Y.val) (Z := {i}) (by simpa) (by simp))
      rw [h]
      decide
    rw [filter_eq_empty_iff.mpr (fun _ _ h => hi (h.2 h.1)),card_empty,Nat.cast_zero]
  simp only [degreeMatrix,evalMatrix,of_apply,Sum.elim_inl,Sum.elim_inr,transpose_apply,
    one_mul,sub_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Matrix.zero_apply]
  have h₁ : (univ.filter fun t => t ∈ Y.val) = Y.val := by ext;simp
  have h₂ : (univ.filter fun e : Edge N => e.val ⊆ Y.val).card = 21 := by
    simpa [Y.property,Nat.choose] using
      (card_between (j := 2) (X := Y.val) (empty_subset _) (by simp))
  rw [h₁,h₂,Y.property];decide

private theorem augmented_product (N : ℕ) :
    (augmented N * (evalMatrix N 7 0)ᵀ).rank ≤ ((threeSeven N).map (Int.cast : ℤ → K)).rank := by
  let L : Matrix (Layer N 3 ⊕ Fin N ⊕ Unit) (Layer N 3) K :=
    of (Sum.elim (1 : Matrix (Layer N 3) (Layer N 3) K) (fun _ _ => 0))
  rw [← mixed_product]
  have he : augmented N * (evalMatrix N 7 0)ᵀ = L * (evalMatrix N 3 1 * (evalMatrix N 7 0)ᵀ) := by
    ext (i|i) Y
    · change (evalMatrix N 3 1 * (evalMatrix N 7 0)ᵀ) i Y =
        ((1 : Matrix (Layer N 3) (Layer N 3) K) * (evalMatrix N 3 1 * (evalMatrix N 7 0)ᵀ)) i Y
      rw [Matrix.one_mul]
    change (degreeMatrix N * (evalMatrix N 7 0)ᵀ) i Y =
      ((0 : Matrix (Fin N ⊕ Unit) (Layer N 3) K) * (evalMatrix N 3 1 * (evalMatrix N 7 0)ᵀ)) i Y
    rw [degree_product,Matrix.zero_mul]
  rw [he]
  exact rank_mul_le_right _ _

theorem three_seven_rank (hN : 9 ≤ N) :
    N.choose 2 ≤ ((threeSeven N).map (Int.cast : ℤ → K)).rank +
      (if N%2 = 0 then N else 0) := by
  have h₅ := eval_rank (h := 7) (d := 0) hN (Or.inr rfl) (zero_mul _)
  have hc : Fintype.card (Nodes N) = N + N.choose 2 := by
    simp [Nodes,Edge]
  split
  next hn =>
    have h₃ := eval_rank (h := 3) (d := 1) (by omega : 3+2 ≤ N) (Or.inl rfl)
      (by rw [one_mul];exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hn))
    have he := rank_mul_ge (evalMatrix N 3 1) (evalMatrix N 7 0)ᵀ
    rw [rank_transpose,hc,mixed_product] at he
    omega
  next hn =>
    have h₃ := augmented_rank (by omega : 5 ≤ N) hn
    have he := rank_mul_ge (augmented N) (evalMatrix N 7 0)ᵀ
    rw [rank_transpose,hc] at he
    have := augmented_product N
    omega

end SignMatrixThresholds.Binary

