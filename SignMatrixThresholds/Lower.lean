module

public import SignMatrixThresholds.Lifting
public import SignMatrixThresholds.Middle
public import Mathlib.Algebra.Field.ZMod

/-! The four rectangles force a finite rank threshold for congruences modulo four. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset

variable {N m : ℕ}

abbrev Target (N m : ℕ) := Pair (small N m) ⊕ Pair (small N m)

theorem rectangles_compress (hN : 4*m ≤ N) :
    ∃ (L : Matrix (Target N m) (Row N m) (ZMod 2))
      (R : Matrix (Col N m) (Target N m) (ZMod 2)),
      L * (rectangles N m).map (Int.cast : ℤ → ZMod 2) * R = 1 := by
  obtain ⟨P,hP⟩ := incidence_split (ZMod 2) (N := N) (m := m) (by omega)
  let Q := doubleBlock P
  let V := doubleBlock (incidence (ZMod 2) N m)
  have hQ : V * Q = 1 := by simp [V,Q,doubleBlock,fromBlocks_multiply,hP]
  have ht : Qᵀ * Vᵀ = 1 := by rw [← transpose_mul,hQ,transpose_one]
  have he : (rectangles N m).map (Int.cast : ℤ → ZMod 2) = fromBlocks V 0 0 Vᵀ := by
    ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
      simp [rectangles,V,doubleBlock,incidence]
  refine ⟨fromBlocks 1 0 0 Qᵀ, fromBlocks Q 0 0 1, ?_⟩
  rw [he]
  simp [fromBlocks_multiply,hQ,ht]

/-- Append the identity on S to the four incidence rectangles. -/
def enlarged (m : ℕ) (S : Word N) : Matrix (Row N m ⊕ ↥S) (Col N m ⊕ ↥S) ℤ :=
  fromBlocks (rectangles N m) 0 0 1

set_option synthInstance.maxSize 512 in
theorem enlarged_compress (hN : 4*m ≤ N) (S : Word N) :
    ∃ (L : Matrix (Target N m ⊕ ↥S) (Row N m ⊕ ↥S) (ZMod 2))
      (R : Matrix (Col N m ⊕ ↥S) (Target N m ⊕ ↥S) (ZMod 2)),
      L * (enlarged m S).map (Int.cast : ℤ → ZMod 2) * R = 1 := by
  obtain ⟨L,R,he⟩ := rectangles_compress hN
  have hb : (enlarged m S).map (Int.cast : ℤ → ZMod 2) =
      fromBlocks ((rectangles N m).map Int.cast) 0 0 1 := by
    ext (i|i) (j|j) <;> simp [enlarged,Matrix.one_apply]
  refine ⟨fromBlocks L 0 0 1, fromBlocks R 0 0 1, ?_⟩
  rw [hb]
  simp [fromBlocks_multiply,he]

set_option synthInstance.maxSize 512 in
theorem witness_lower (hm : 0 < m) (hN : 4*m ≤ N) {A : Mat N}
    (h : Matches 2 A (matrix N (witness N m))) :
    4 * volume N m + (N-2*m-1) ≤ qrank A := by
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq
    (show 2*m ≤ (univ : Word N).card by simp; omega)
  obtain ⟨hr,hc,huu⟩ := witness_anchor hN hu
  obtain ⟨S,X,Z,hs,hx,hz,hxz⟩ := middle_block hm hN hu
  let rwrd : Row N m ⊕ ↥S → Word N := Sum.elim rowWord X
  let cwrd : Col N m ⊕ ↥S → Word N := Sum.elim colWord Z
  let r : (Row N m ⊕ ↥S) ⊕ Unit → Word N := Sum.elim rwrd (fun _ => U)
  let c : (Col N m ⊕ ↥S) ⊕ Unit → Word N := Sum.elim cwrd (fun _ => U)
  obtain ⟨L,R,hcpr⟩ := enlarged_compress hN S
  have he (i : Row N m ⊕ ↥S) (j : Col N m ⊕ ↥S) :
      matrix N (witness N m) (rwrd i) (cwrd j) = 1 - 2 * enlarged m S i j := by
    rcases i with i|i <;> rcases j with j|j
    · exact witness_entries hN i j
    · simpa [enlarged,rwrd,cwrd] using (witness_anchor hN (hz j).1).1 i
    · simpa [enlarged,rwrd,cwrd] using (witness_anchor hN (hx i).1).2.1 j
    · exact hxz i j
  have hc₁ (i : Row N m ⊕ ↥S) (j : Col N m ⊕ ↥S) :
      (4 : ℤ) ∣ 1 - 2 * enlarged m S i j - A (rwrd i) (cwrd j) := by
    rw [← he]
    exact h _ _
  have hc₂ (j : (Col N m ⊕ ↥S) ⊕ Unit) : (4 : ℤ) ∣ 1 - A U (c j) := by
    rcases j with (j|j)|⟨⟩
    · rw [← hc j]
      exact h _ _
    · rw [← (hz j).2]
      exact h _ _
    · rw [← huu]
      exact h _ _
  have hc₃ (i : Row N m ⊕ ↥S) : (4 : ℤ) ∣ 1 - A (rwrd i) U := by
    rcases i with i|i
    · rw [← hr i]
      exact h _ _
    · rw [← (hx i).2]
      exact h _ _
  have hle := rank_with_anchor (A.submatrix r c) (enlarged m S) L R hcpr hc₁ hc₂ hc₃
  have ht : Fintype.card (Target N m ⊕ ↥S) = 4 * volume N m + (N-2*m-2) := by
    simp only [Target,Pair,Fintype.card_sum,Fintype.card_coe,card_small,hs]
    omega
  rw [ht,add_assoc, show N-2*m-2+1 = N-2*m-1 by omega] at hle
  exact hle.trans (rank_submatrix_le (A.map (Int.cast : ℤ → ℚ)) r c)

/-- No prime restriction on m+1 and no symmetry assumption on the approximant. -/
theorem lower_bound (hm : 0 < m) (hN : 4*m ≤ N) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → 4 * volume N m + (N-2*m-1) ≤ qrank A :=
  ⟨witness N m, witness_maximal hm hN, matrix_invariant _ _, fun _ h => witness_lower hm hN h⟩

/-- A uniform budget for congruence modulo four on the maximal-gcd class. -/
def Budget (N m r : ℕ) : Prop :=
  ∀ f : Table, Maximal N m f → ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A ≤ r

theorem threshold_bounds (hm : 2 ≤ m) (hp : (m+1).Prime) (hN : 4*m ≤ N) :
    ∃ r : ℕ, IsLeast {r | Budget N m r} r ∧
      4 * volume N m + (N-2*m-1) ≤ r ∧ r ≤ 4 * volume N m + (N-2*m+1) * (N+1) := by
  have hu : Budget N m (4 * volume N m + (N-2*m+1)*(N+1)) := by
    intro f hf
    have h₂ : volume N 2 = N+1 := by simp [volume,sum_range_succ,add_comm]
    rw [← h₂]
    exact upper_bound hf.1 hf.2.1 hm hp (by omega) 2
  classical
  have hb : ∃ r, Budget N m r := ⟨_,hu⟩
  refine ⟨Nat.find hb, ⟨Nat.find_spec hb,fun _ h => Nat.find_min' hb h⟩,?_,Nat.find_min' hb hu⟩
  obtain ⟨f,hf,_,hl⟩ := lower_bound (show 0 < m by omega) hN
  obtain ⟨A,_,ha,hr⟩ := Nat.find_spec hb f hf
  exact (hl A ha).trans hr

end SignMatrixThresholds
