module

public import SignMatrixThresholds.Layers
public import SignMatrixThresholds.AllOrders
public import SignMatrixThresholds.Affine

/-! Adding equal-weight blocks to a rectangular compression. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N : ℕ}

private abbrev Pack (N : ℕ) (s : Finset ℕ) := Σ a : ↥s, Layer N a.val

private abbrev PackDir (N : ℕ) (s : Finset ℕ) := Σ a : ↥s, Directions N a.val

private def packMat (N : ℕ) (s : Finset ℕ) : Matrix (Pack N s) (Pack N s) ℤ :=
  blockDiagonal' (fun a : ↥s => layerBlock N a.val)

private theorem pack_compress {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a < N) :
    ∃ (L : Matrix (PackDir N s) (Pack N s) (ZMod 2))
      (R : Matrix (Pack N s) (PackDir N s) (ZMod 2)),
      L * (packMat N s).map (Int.cast : ℤ → ZMod 2) * R = 1 := by
  choose L R h using fun a : ↥s => layer_compression (hs _ a.property).1 (hs _ a.property).2
  refine ⟨blockDiagonal' L,blockDiagonal' R,?_⟩
  rw [packMat,blockDiagonal'_map _ _ (by simp),← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp_rw [h]
  exact blockDiagonal'_one

private theorem card_pack {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a < N) :
    Fintype.card (PackDir N s) = ∑ a ∈ s, layerCost N a := by
  unfold PackDir
  rw [Fintype.card_sigma,← sum_coe_sort s (layerCost N)]
  apply sum_congr rfl
  intro a _
  have := hs _ a.property
  have hd (k : ℕ) : Fintype.card (Fin k ⊕ Unit) = k+1 := by simp
  rw [hd]
  unfold layerCost
  split <;> omega

private theorem layer_matches {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a < N)
    (i j : Pack N s) :
    (4 : ℤ) ∣ 1 - 2 * packMat N s i j - matrix N staircase i.2.val j.2.val := by
  obtain ⟨a,X⟩ := i
  obtain ⟨b,Z⟩ := j
  by_cases h : a = b
  · subst b
    simp only [packMat,blockDiagonal'_apply_eq,layerBlock,of_apply,matrix,staircase,
      X.property,Z.property,(hs _ a.property).1,and_self,ite_true]
    let u := a.val-1 + (X.val ∩ Z.val).card
    obtain ⟨T,_,ht⟩ := exists_subset_card_eq (show u ≤ (univ : Word (u+1)).card by simp)
    have he := truncation (s := -1) (Or.inr rfl) 2 T
    rw [trunc_two,ht] at he
    apply dvd_neg.mp
    convert he using 1
    · norm_num
    unfold u
    ring
  have hn : a.val ≠ b.val := fun e => h (Subtype.ext e)
  simp [packMat,blockDiagonal'_apply_ne _ _ _ h,matrix,staircase,X.property,Z.property,hn]

set_option synthInstance.maxSize 512 in
theorem extend_lower {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq D] {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a < N)
    (w : I → Word N) (v : J → Word N) (U : Word N)
    (B : Matrix I J ℤ) (L : Matrix D I (ZMod 2)) (R : Matrix J D (ZMod 2))
    (he : L * B.map (Int.cast : ℤ → ZMod 2) * R = 1) {Y A : Mat N}
    (hb : ∀ i j, Y (w i) (v j) = 1 - 2 * B i j)
    (hr : ∀ i, Y (w i) U = 1) (hc : ∀ j, Y U (v j) = 1) (hu : Y U U = 1)
    (hy : ∀ X : Word N, X.card ∈ s → ∀ Z, Z.card ∈ s → Y X Z = matrix N staircase X Z)
    (ht : ∀ X : Word N, X.card ∈ s →
      (∀ i, Y (w i) X = 1) ∧ (∀ j, Y X (v j) = 1) ∧ Y X U = 1 ∧ Y U X = 1)
    (h : Matches 2 A Y) :
    Fintype.card D + (∑ a ∈ s, layerCost N a) + 1 ≤ qrank A := by
  obtain ⟨P,Q,hpq⟩ := pack_compress hs
  let B' := fromBlocks B 0 0 (packMat N s)
  have hcmp : fromBlocks L 0 0 P * B'.map (Int.cast : ℤ → ZMod 2) * fromBlocks R 0 0 Q = 1 := by
    have hmap : B'.map (Int.cast : ℤ → ZMod 2) =
        fromBlocks (B.map Int.cast) 0 0 ((packMat N s).map Int.cast) := by
      ext (i|i) (j|j) <;> simp [B']
    rw [hmap]
    simp [fromBlocks_multiply,he,hpq]
  let t (i : Pack N s) := i.2.val
  have ht' (i : Pack N s) : (t i).card ∈ s := i.2.property.symm ▸ i.1.property
  let w' : I ⊕ Pack N s → Word N := Sum.elim w t
  let v' : J ⊕ Pack N s → Word N := Sum.elim v t
  let r : (I ⊕ Pack N s) ⊕ Unit → Word N := Sum.elim w' (fun _ => U)
  let c : (J ⊕ Pack N s) ⊕ Unit → Word N := Sum.elim v' (fun _ => U)
  have hB (i : I ⊕ Pack N s) (j : J ⊕ Pack N s) :
      (4 : ℤ) ∣ 1 - 2 * B' i j - A (w' i) (v' j) := by
    have hd : (4 : ℤ) ∣ 1 - 2 * B' i j - Y (w' i) (v' j) := by
      rcases i with i|i <;> rcases j with j|j
      · simp [w',v',B',hb]
      · simp [w',v',B',(ht _ (ht' j)).1 i]
      · simp [w',v',B',(ht _ (ht' i)).2.1 j]
      · simp only [w',v',B',Sum.elim_inr,fromBlocks_apply₂₂,hy _ (ht' i) _ (ht' j)]
        exact layer_matches hs i j
    exact (sub_add_sub_cancel _ (Y (w' i) (v' j)) _ ▸ dvd_add hd (h _ _))
  have h₁ (j : (J ⊕ Pack N s) ⊕ Unit) : (4 : ℤ) ∣ 1 - A U (c j) := by
    have hx : Y U (c j) = 1 := by
      rcases j with (j|j)|⟨⟩
      · exact hc j
      · exact (ht _ (ht' j)).2.2.2
      · exact hu
    rw [← hx]
    exact h _ _
  have h₂ (i : I ⊕ Pack N s) : (4 : ℤ) ∣ 1 - A (w' i) U := by
    have hx : Y (w' i) U = 1 := by
      rcases i with i|i
      · exact hr i
      · exact (ht _ (ht' i)).2.2.1
    rw [← hx]
    exact h _ _
  have hle := rank_with_anchor (A.submatrix r c) B' _ _ hcmp hB h₁ h₂
  rw [Fintype.card_sum,card_pack hs] at hle
  exact hle.trans (rank_submatrix_le (A.map (Int.cast : ℤ → ℚ)) r c)

theorem layer_sum (hN : 0 < N) (n : ℕ) :
    (∑ a ∈ Ico 1 (n+1), layerCost N a) + (if N%2 = 0 then n/2 else 0) = n*N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega),Nat.succ_mul]
    unfold layerCost at *
    split_ifs at * <;> omega

def loss (N : ℕ) := if N%2 = 0 then N/2-1 else 0

theorem packed_staircase (hN : 2 ≤ N) {A : Mat N}
    (h : Matches 2 A (matrix N staircase)) :
    (N-1)*N + 2 ≤ qrank A + loss N := by
  let w (_ : Unit) := (univ : Word N)
  have hs : ∀ a ∈ Ico 1 N, 0 < a ∧ a < N := fun _ h => mem_Ico.mp h
  have hh (X : Word N) (hx : X.card ∈ Ico 1 N) :
      (∀ i, matrix N staircase (w i) X = 1) ∧ (∀ j, matrix N staircase X (w j) = 1) ∧
        matrix N staircase X ∅ = 1 ∧ matrix N staircase ∅ X = 1 := by
    have hx' := (mem_Ico.mp hx).2
    simp [w,matrix,staircase,hx'.ne,hx'.ne']
  have hb (i j : Unit) : matrix N staircase (w i) (w j) = 1 - 2*(1 : Matrix Unit Unit ℤ) i j := by
    cases i
    cases j
    simp only [w,matrix,of_apply,staircase,inter_self,card_univ,Fintype.card_fin,
      show 0 < N by omega,and_self,ite_true,one_apply_eq]
    rw [show N-1+N = 2*(N-1)+1 by omega,pow_succ,(even_two_mul _).neg_one_pow]
    norm_num
  have hc : (1 : Matrix Unit Unit ℤ).map (Int.cast : ℤ → ZMod 2) = 1 := by
    ext i j
    simp [one_apply]
  have hl := extend_lower hs w w ∅ 1 (1 : Matrix Unit Unit (ZMod 2)) 1
    (by rw [hc,one_mul,one_mul]) hb (by simp [w,matrix,staircase,show N ≠ 0 by omega])
    (by simp [w,matrix,staircase]) (by simp [matrix,staircase]) (fun _ _ _ _ => rfl) hh h
  have hs' := layer_sum (N := N) (by omega) (N-1)
  rw [Nat.sub_add_cancel (by omega)] at hs'
  rw [Fintype.card_unit] at hl
  unfold loss
  split_ifs at * <;> omega

theorem simultaneous_packed (hN : 2 ≤ N) :
    ∃ f : Table, Invariant (matrix N f) ∧
      (∀ m, 0 < m → 2*m ≤ N → Maximal N m f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → (N-1)*N + 2 ≤ qrank A + loss N :=
  ⟨staircase,matrix_invariant _ _,fun _ hm hN => staircase_maximal hm hN,
    fun _ h => packed_staircase hN h⟩

theorem second_order_bounds (hN : 4 ≤ N) :
    ∃ r, IsLeast {r | MatrixBudget N 2 r} r ∧
      (N-1)*N + 2 ≤ r + loss N ∧ r ≤ (N-1)*N + 2 ∧
      (N%2 ≠ 0 → r = (N-1)*N + 2) := by
  obtain ⟨r,hr⟩ := least_budget N 2
  have hu : r ≤ (N-1)*N + 2 := by
    apply hr.2
    apply (matrix_budget_iff _ _ _).mpr
    exact fun _ hf => second_order_upper (by omega) hf.1 hf.2.1
  obtain ⟨A,_,ha,hq⟩ := (matrix_budget_iff _ _ _).mp hr.1 _
    (staircase_maximal (m := 2) (by decide) hN)
  have hl := (packed_staircase (by omega) ha).trans (Nat.add_le_add hq le_rfl)
  refine ⟨r,hr,hl,hu,fun h => ?_⟩
  simp only [loss,ite_eq_right h,add_zero] at hl
  exact le_antisymm hu hl

theorem packed_at_twelve : ∃ r, IsLeast {r | MatrixBudget 12 2 r} r ∧ 129 ≤ r ∧ r ≤ 134 := by
  obtain ⟨r,hr,h₁,h₂,_⟩ := second_order_bounds (N := 12) (by decide)
  norm_num [loss] at h₁ h₂
  exact ⟨r,hr,by omega,h₂⟩

end SignMatrixThresholds
