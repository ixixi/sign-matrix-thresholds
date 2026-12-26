module

public import SignMatrixThresholds.Tables

/-! Passing a rectangular rank obstruction through an integral lift. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]

private def liftEntries (A : Matrix I J (ZMod 2)) : Matrix I J ℤ :=
  A.map (fun a => (a.val : ℤ))

omit [Fintype I] [Fintype J] in
private theorem liftEntries_mod (A : Matrix I J (ZMod 2)) :
    (liftEntries A).map (Int.castRingHom (ZMod 2)) = A := by
  ext i j
  simp [liftEntries]

/-- An identity obtained by compression modulo 2 survives as a rank bound over ℚ. -/
theorem rank_of_compression (M : Matrix I J ℤ)
    (L : Matrix D I (ZMod 2)) (R : Matrix J D (ZMod 2))
    (h : L * M.map (Int.cast : ℤ → ZMod 2) * R = 1) :
    Fintype.card D ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  let H := liftEntries L * M * liftEntries R
  have hm : H.map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [show H = _ from rfl, Matrix.map_mul, Matrix.map_mul, liftEntries_mod, liftEntries_mod]
    exact h
  have hd : H.det ≠ 0 := by
    intro hz
    have he := (Int.castRingHom (ZMod 2)).map_det H
    rw [hz, map_zero, RingHom.mapMatrix_apply, hm, det_one] at he
    exact zero_ne_one he
  have hq : (H.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa
  rw [← rank_of_det_ne_zero hq, show H = _ from rfl, Matrix.map_mul, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private def normalize (M : Matrix (I ⊕ Unit) (J ⊕ Unit) ℤ) :
    Matrix (I ⊕ Unit) (J ⊕ Unit) ℤ :=
  of fun i j => match i with
  | .inl a => (M (.inr ()) j - M (.inl a) j) / 2
  | .inr _ => M (.inr ()) j

/-- The extra row and column contribute one additional dimension. -/
theorem rank_with_anchor [DecidableEq I] (M : Matrix (I ⊕ Unit) (J ⊕ Unit) ℤ)
    (B : Matrix I J ℤ) (L : Matrix D I (ZMod 2)) (R : Matrix J D (ZMod 2))
    (h : L * B.map (Int.cast : ℤ → ZMod 2) * R = 1)
    (hB : ∀ i j, (4 : ℤ) ∣ 1 - 2 * B i j - M (.inl i) (.inl j))
    (hr : ∀ j, (4 : ℤ) ∣ 1 - M (.inr ()) j)
    (hc : ∀ i, (4 : ℤ) ∣ 1 - M (.inl i) (.inr ())) :
    Fintype.card D + 1 ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  let e : Matrix Unit J (ZMod 2) := of fun _ _ => 1
  let A := normalize M
  have hmod : A.map (Int.cast : ℤ → ZMod 2) =
      fromBlocks (B.map (Int.cast : ℤ → ZMod 2)) 0 e 1 := by
    have aux (x y z : ℤ) (hx : 4 ∣ 1-x) (hy : 4 ∣ 1-2*z-y) :
        (((x-y)/2 : ℤ) : ZMod 2) = z := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
    have odd (j : J ⊕ Unit) : (M (.inr ()) j : ZMod 2) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one (R := ZMod 2), ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := hr j
      norm_num
      omega
    ext (i|u) (j|v)
    · exact aux _ _ _ (hr _) (hB i j)
    · cases v
      simpa [A, normalize] using aux _ _ 0 (hr (.inr ())) (show (4 : ℤ) ∣ 1 - 2*0 - M (.inl i) (.inr ()) by
        simpa using hc i)
    · exact odd _
    · cases u; cases v
      simpa [A,normalize] using odd (.inr ())
  let S : Matrix (D ⊕ Unit) (I ⊕ Unit) (ZMod 2) := fromBlocks L 0 0 1
  let T : Matrix (J ⊕ Unit) (D ⊕ Unit) (ZMod 2) := fromBlocks R 0 (-(e * R)) 1
  have hprod : S * A.map (Int.cast : ℤ → ZMod 2) * T = 1 := by
    rw [hmod]
    simp [S,T,fromBlocks_multiply,h]
  let F : Matrix (I ⊕ Unit) (I ⊕ Unit) ℚ :=
    fromBlocks ((-1 / 2 : ℚ) • (1 : Matrix I I ℚ)) (of fun _ _ => 1/2) 0 1
  have hq : A.map (Int.cast : ℤ → ℚ) = F * M.map (Int.cast : ℤ → ℚ) := by
    ext (i|u) j
    · have hrj := hr j
      have he : (2 : ℤ) ∣ M (.inr ()) j - M (.inl i) j := by
        rcases j with j|⟨⟩
        · have := hB i j; omega
        · change 2 ∣ M (.inr ()) (.inr ()) - M (.inl i) (.inr ())
          have h1 := hr (.inr ())
          have h2 := hc i
          omega
      simp [F,A,normalize,mul_apply,Fintype.sum_sum_type,one_apply,ite_mul,
        Int.cast_div_charZero he]
      ring
    · cases u
      simp [F,A,normalize,mul_apply,Fintype.sum_sum_type]
  have hle := rank_of_compression A S T hprod
  rw [hq, Fintype.card_sum, Fintype.card_unit] at hle
  exact hle.trans (rank_mul_le_right _ _)

end SignMatrixThresholds
