module

public import SignMatrixThresholds.BinaryBlocks

/-! Applying the binary rank bounds to six copies of each rectangle. -/

@[expose] public section
namespace SignMatrixThresholds.Binary
open Matrix Finset

variable {I J P Q D E : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
  [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def Compresses (B : Matrix I J ℤ) (D : Type) [Fintype D] [DecidableEq D] : Prop :=
  ∃ (L : Matrix D I K) (R : Matrix J D K), L * B.map (Int.cast : ℤ → K) * R = 1

abbrev Dims (B : Matrix I J ℤ) := Fin (B.map (Int.cast : ℤ → K)).rank

theorem compress_rank (B : Matrix I J ℤ) : Compresses B (Dims B) := by
  let M := B.map (Int.cast : ℤ → K)
  let U := LinearMap.range M.mulVecLin
  let V := Module.finBasis K U
  have he (i : Dims B) : ∃ y, M *ᵥ y = (V i).val := (V i).property
  choose R hR using he
  let C : Matrix J (Dims B) K := of fun j i => R i j
  have hi : LinearIndependent K (M*C)ᵀ.row := by
    have hh : (M*C)ᵀ.row = fun i : Dims B => (V i).val := by
      funext i j
      exact congrFun (hR i) j
    rw [hh]
    exact V.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨P,hP⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hi.rank_matrix)
  refine ⟨Pᵀ,C,?_⟩
  rw [Matrix.mul_assoc,← transpose_transpose (M*C),← transpose_mul,hP,transpose_one]

theorem Compresses.transpose {B : Matrix I J ℤ} (h : Compresses B D) : Compresses Bᵀ D := by
  obtain ⟨L,R,he⟩ := h
  refine ⟨Rᵀ,Lᵀ,?_⟩
  rw [transpose_map,← transpose_mul,← transpose_mul,← Matrix.mul_assoc,he,transpose_one]

theorem Compresses.append {B : Matrix I J ℤ} {C : Matrix P Q ℤ}
    (h : Compresses B D) (g : Compresses C E) : Compresses (fromBlocks B 0 0 C) (D ⊕ E) := by
  obtain ⟨L,R,he⟩ := h
  obtain ⟨M,T,hf⟩ := g
  have hm : (fromBlocks B 0 0 C).map (Int.cast : ℤ → K) =
      fromBlocks (B.map Int.cast) 0 0 (C.map Int.cast) := by
    ext (i|i) (j|j) <;> simp
  refine ⟨fromBlocks L 0 0 M,fromBlocks R 0 0 T,?_⟩
  rw [hm]
  simp [fromBlocks_multiply,he,hf]

abbrev Left (N : ℕ) := Layer N 2 ⊕ Layer N 3
abbrev Right (N : ℕ) := Layer N 6 ⊕ Layer N 7
abbrev Twice (I : Type) := I ⊕ I
abbrev Rows (N : ℕ) := Twice (Left N) ⊕ Twice (Right N)
abbrev Cols (N : ℕ) := Twice (Right N) ⊕ Twice (Left N)
abbrev Sizes (N : ℕ) := Twice (Twice (Dims (twoSix N) ⊕ Dims (threeSeven N)))

def corner (N : ℕ) := doubleBlock (fromBlocks (twoSix N) 0 0 (threeSeven N))
def blocks (N : ℕ) : Matrix (Rows N) (Cols N) ℤ :=
  fromBlocks (corner N) 0 0 (corner N)ᵀ

set_option synthInstance.maxSize 1024 in
theorem blocks_compress (N : ℕ) : Compresses (blocks N) (Sizes N) := by
  have hx := (compress_rank (twoSix N)).append (compress_rank (threeSeven N))
  have hy := hx.append hx
  exact hy.append hy.transpose

set_option synthInstance.maxSize 1024 in
theorem sizes_count {N : ℕ} (hN : 9 ≤ N) :
    8*N.choose 2 ≤ Fintype.card (Sizes N) + (if N%2 = 0 then 4*N else 0) := by
  have h := two_six_rank (by omega : 8 ≤ N)
  have h' := three_seven_rank hN
  simp only [Sizes,Twice,Dims,Fintype.card_sum,Fintype.card_fin]
  split_ifs at * <;> omega

def enlarged (N : ℕ) : Matrix (Rows N ⊕ Unit) (Cols N ⊕ Unit) ℤ :=
  fromBlocks (blocks N) 0 0 1

set_option synthInstance.maxSize 2048 in
theorem enlarged_compress (N : ℕ) : Compresses (enlarged N) (Sizes N ⊕ Unit) := by
  have he : Compresses (1 : Matrix Unit Unit ℤ) Unit := by
    refine ⟨1,1,?_⟩
    ext i j
    simp [one_apply]
  exact (blocks_compress N).append he

end SignMatrixThresholds.Binary
