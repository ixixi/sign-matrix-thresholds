module

public import SignMatrixThresholds.Harmonic

/-! Rank bookkeeping for direct sums and compensated changes of coordinates. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem rank_diagonal_form (A : Matrix I I K) :
    ∃ (L R : Matrix I I K) (w : I → K), IsUnit L ∧ IsUnit R ∧ L*A*R = diagonal w := by
  obtain ⟨L,R,e,hL,hR,he⟩ := A.exists_rank_normal_form
  rw [← diagonal_one,← diagonal_zero,fromBlocks_diagonal,submatrix_diagonal_equiv] at he
  exact ⟨L,R,_,hL,hR,he⟩

theorem rank_blocks (B : I → Matrix J J K) :
    (blockDiagonal' B).rank = ∑ i, (B i).rank := by
  classical
  choose L R w hL hR he using fun i => rank_diagonal_form (B i)
  have hu (M : I → Matrix J J K) (hM : ∀ i, IsUnit (M i)) :
      IsUnit (blockDiagonal' M).det := by
    choose P hp using fun i => (isUnit_iff_exists_inv.mp (hM i))
    have h : blockDiagonal' M * blockDiagonal' P = 1 := by
      rw [← blockDiagonal'_mul]
      simp_rw [hp]
      exact blockDiagonal'_one
    exact isUnit_iff_exists_inv.mpr ⟨(blockDiagonal' P).det,by rw [← det_mul,h,det_one]⟩
  have hb (i : I) : (B i).rank = ∑ j, if w i j ≠ 0 then 1 else 0 := by
    rw [← rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hL i)),
      ← rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hR i)),he,
      rank_diagonal,Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [← rank_mul_eq_right_of_isUnit_det _ _ (hu L hL),
    ← rank_mul_eq_left_of_isUnit_det _ _ (hu R hR),
    ← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp_rw [he,hb]
  rw [blockDiagonal'_diagonal,rank_diagonal,Fintype.card_subtype]
  simpa only [Fintype.sum_sigma,Nat.cast_id] using (sum_boole (R := ℕ)
    (fun x : Σ _ : I, J => w x.1 x.2 ≠ 0) univ).symm

omit [Fintype J] [DecidableEq J] in
theorem rank_factor (A : Matrix I I K) :
    ∃ (L : Matrix I (Fin A.rank) K) (R : Matrix (Fin A.rank) I K), L*R = A := by
  obtain ⟨U,V,e,hU,hV,he⟩ := A.exists_rank_normal_form
  let B : Matrix (Fin A.rank ⊕ Fin (Fintype.card I - A.rank)) (Fin A.rank) K :=
    of fun i j => (if i = Sum.inl j then 1 else 0)
  have hb : B*Bᵀ = fromBlocks 1 0 0 0 := by
    ext (x|x) (y|y) <;> simp [B,mul_apply,one_apply,eq_comm]
  have hc : (B.submatrix e id) * (Bᵀ.submatrix id e) = U*A*V := by
    rw [he,← hb,submatrix_mul B Bᵀ e id e Function.bijective_id]
  refine ⟨U⁻¹ * B.submatrix e id,Bᵀ.submatrix id e * V⁻¹,?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (B.submatrix e id),hc,
    Matrix.mul_assoc (U*A),mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hV),
    Matrix.mul_one,← Matrix.mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU),
    Matrix.one_mul]

end SignMatrixThresholds
