module

public import SignMatrixThresholds.RankTools

/-! Free lifts from a binary matrix with its empty row and column cleared. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Matrix Finset
variable {N : ℕ}

/-- Flip the row and column signs so that the empty row and column are positive,
then record negative signs by ones in the binary field. -/
def binary (Y : Mat N) : Matrix (Word N) (Word N) (ZMod 2) :=
  of fun X Z => (((1 - Y X ∅ * Y ∅ ∅ * Y ∅ Z * Y X Z) / 2 : ℤ) : ZMod 2)

theorem binary_zero {Y : Mat N} (hs : ∀ X Z, Sign (Y X Z)) (X : Word N) :
    binary Y ∅ X = 0 ∧ binary Y X ∅ = 0 := by
  rcases hs ∅ ∅ with h|h <;> rcases hs ∅ X with h'|h' <;> rcases hs X ∅ with h''|h'' <;>
    norm_num [binary,h,h',h'']

theorem binary_invariant {Y : Mat N} (hi : Invariant Y)
    (e : Equiv.Perm (Fin N)) (X Z : Word N) :
    binary Y (X.map e.toEmbedding) (Z.map e.toEmbedding) = binary Y X Z := by
  have hx := hi e X ∅
  have hz := hi e ∅ Z
  simp only [map_empty] at hx hz
  simp only [binary,of_apply,hx,hz,hi e X Z]

private theorem restore (a b c d t : ℤ) (ha : Sign a) (hb : Sign b)
    (hc : Sign c) (hd : Sign d)
    (ht : (t : ZMod 2) = (((1 - a * b * c * d) / 2 : ℤ) : ZMod 2)) :
    (2 : ℤ)^2 ∣ d - a * b * c * (1 - 2 * t) := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at ht ⊢ <;> omega

/-- No invariance assumption is needed on the sign matrix in this construction. -/
theorem binary_lift {Y : Mat N} (hs : ∀ X Z, Sign (Y X Z)) :
    ∃ B : Mat N, Matches 2 B Y ∧ qrank B ≤ (binary Y).rank + 1 := by
  obtain ⟨L,R,he⟩ := rank_factor (binary Y)
  let P := L.map (fun a => (a.val : ℤ))
  let Q := R.map (fun a => (a.val : ℤ))
  have hp : P.map (Int.castRingHom (ZMod 2)) = L := by ext; simp [P]
  have hq : Q.map (Int.castRingHom (ZMod 2)) = R := by ext; simp [Q]
  have hm : (P*Q).map (Int.castRingHom (ZMod 2)) = binary Y := by
    rw [Matrix.map_mul,hp,hq,he]
  let I := Fin (binary Y).rank ⊕ Unit
  let U : Matrix (Word N) I ℤ :=
    of fun X => Sum.elim (fun i => -2 * (Y X ∅ * Y ∅ ∅) * P X i) (fun _ => Y X ∅ * Y ∅ ∅)
  let V : Matrix I (Word N) ℤ :=
    of (Sum.elim (fun i Z => Q i Z * Y ∅ Z) (fun _ Z => Y ∅ Z))
  refine ⟨U*V,?_,?_⟩
  · intro X Z
    have hr := restore _ _ _ _ ((P*Q) X Z) (hs X ∅) (hs ∅ ∅) (hs ∅ Z) (hs X Z)
      (congrArg (fun M => M X Z) hm)
    convert hr using 1
    rw [mul_apply,Fintype.sum_sum_type]
    simp only [U,V,of_apply,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      ← mul_assoc,← Finset.sum_mul]
    simp only [mul_assoc,← Finset.mul_sum,mul_apply]
    ring
  change ((U*V).map (Int.castRingHom ℚ)).rank ≤ _
  rw [Matrix.map_mul]
  apply (rank_mul_le_left _ _).trans
  apply (rank_le_card_width _).trans
  simp [I]

end SignMatrixThresholds.Eight
