module

public import SignMatrixThresholds.MeanRank

/-! The first harmonic block remains invertible on the positive proper weights. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset

variable {N : ℕ}
private abbrev K := ZMod 2

private def proper (i : Fin (N-1)) : Weight N := ⟨i.val+1,by omega⟩

private theorem slope_inverse (_hN : 4 ≤ N) (B : Matrix (Fin (N-1)) (Fin (N-1)) K)
    (hb : ∀ i j, B i j = (slope N (i.val+1) (j.val+1) : K) ∨
      (N = 4 ∧ i.val+1 = 2 ∧ j.val+1 = 2)) :
    ∃ R, B * R = 1 := by
  by_cases he : N = 4
  · subst N
    let d : K := B 1 1
    let U : Matrix (Fin 3) (Fin 3) K := of fun i j =>
      if i=1 ∧ j=1 then d else slope 4 (i.val+1) (j.val+1)
    have hu : B = U := by
      ext i j
      by_cases h : i=1 ∧ j=1
      · obtain ⟨rfl,rfl⟩ := h
        simp [U,d]
      rcases hb i j with ht|ht
      · simp [U,h,ht]
      exact (h ⟨Fin.ext (by simp;omega),Fin.ext (by simp;omega)⟩).elim
    rw [hu]
    refine ⟨of fun i j => if i=0 ∧ j=0 then d else if i.val+j.val = 1 ∨ (i=2 ∧ j=2)
      then 1 else 0,?_⟩
    unfold U
    generalize d = x
    ext i j
    fin_cases i <;> fin_cases j <;> revert x <;> decide
  have hu : B = 1 := by
    ext i j
    have hl : i.val+1 < N := by omega
    rcases hb i j with ht|ht
    · simp [ht,slope,he,hl,one_apply,Fin.ext_iff]
    omega
  exact ⟨1,by rw [hu,one_mul]⟩

theorem slope_rank (hN : 4 ≤ N) (B : Square N) (W : ZSquare N) (z : ℚ)
    (he : ∀ a b, (W a b : ℚ) = z * B a b)
    (hw : ∀ a b, 4 ∣ W a b - levelQ N a b ∨
      (N = 4 ∧ a.val = 2 ∧ b.val = 2 ∧ 2 ∣ W a b)) :
    N-1 ≤ B.rank := by
  let T : Matrix (Fin (N-1)) (Fin (N-1)) ℤ :=
    of fun i j => W (proper i) (proper j) / 2
  have ht (i j : Fin (N-1)) :
      (T i j : K) = (slope N (i.val+1) (j.val+1) : K) ∨
      (N = 4 ∧ i.val+1 = 2 ∧ j.val+1 = 2) := by
    rcases hw (proper i) (proper j) with h|⟨h₁,h₂,h₃,_⟩
    · left
      rw [← sub_eq_zero,← Int.cast_natCast,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [levelQ,of_apply,proper] at h
      simp only [T,of_apply,proper]
      omega
    exact Or.inr ⟨h₁,h₂,h₃⟩
  obtain ⟨R,hR⟩ := slope_inverse hN (T.map Int.cast) ht
  have h := rank_of_compression T 1 R (by rw [one_mul,hR])
  have hq : T.map (Int.cast : ℤ → ℚ) = ((z/2) • (1 : Matrix (Fin (N-1)) (Fin (N-1)) ℚ)) *
      B.submatrix proper proper := by
    rw [Matrix.smul_mul,Matrix.one_mul]
    ext i j
    have hd : 2 ∣ W (proper i) (proper j) := by
      rcases hw (proper i) (proper j) with hh|hh
      · simp only [levelQ,of_apply] at hh
        omega
      exact hh.2.2.2
    simp only [T,map_apply,of_apply,Matrix.smul_apply,smul_eq_mul,submatrix_apply,
      Int.cast_div_charZero hd,he,Int.cast_ofNat]
    ring
  rw [Fintype.card_fin,hq] at h
  exact h.trans ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))

theorem affine_forced (hN : 4 ≤ N) (hn : N%2 = 0) {p q n : ℕ} (h : splitLength N p q n)
    {C : ZCoeff N} (hc : Bounded (rational C))
    (hP : ∀ a b, 4 ∣ C 0 a b - levelP N p a b)
    (hQ : ∀ a b, 4 ∣ C 1 a b - levelQ N a b) :
    (N-1)*N+2 ≤ (affineMatrix (rational C)).rank := by
  have hu := mean_full hN hn h hP hQ
  have hv := slope_rank hN (rational C 1) (C 1) 1 (by simp [rational])
    (fun a b => Or.inl (hQ a b))
  rw [affine_formula hc (by omega)]
  have he : (N-1)*N+2 = N+1+(N-1)*(N-1) := by
    rw [show (N-1)*N=(N-1)*(N-1)+(N-1) by rw [← Nat.mul_succ,show (N-1).succ=N by omega]]
    omega
  rw [he]
  exact Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)

end SignMatrixThresholds
