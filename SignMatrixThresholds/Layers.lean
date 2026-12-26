module

public import SignMatrixThresholds.Diagonal

/-! Compression of equal-weight blocks over the binary field. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N a : ℕ}

/-- A layer with fixed weight. -/
abbrev Layer (N a : ℕ) := {X : Word N // X.card = a}

/-- An integral representative for the binary block on weight a. -/
def layerBlock (N a : ℕ) : Matrix (Layer N a) (Layer N a) ℤ :=
  of fun X Z => ((a-1 + (X.val ∩ Z.val).card : ℕ) : ℤ)

private abbrev K := ZMod 2
private abbrev bit (i : Fin N) (Z : Layer N a) : K := if i ∈ Z.val then 1 else 0

private theorem swap_words (ha : 0 < a) (hN : a < N) {i j : Fin N} (h : i ≠ j) :
    ∃ U V : Layer N a, ∀ r, bit r U - bit r V =
      (if r = i then 1 else 0) - (if r = j then 1 else 0) := by
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq
    (show a-1 ≤ (({i,j} : Word N)ᶜ).card by simp [card_compl,h]; omega)
  have hi : i ∉ X := fun e => mem_compl.mp (hX e) (by simp)
  have hj : j ∉ X := fun e => mem_compl.mp (hX e) (by simp)
  refine ⟨⟨insert i X,by rw [card_insert_of_notMem hi,hc]; omega⟩,
    ⟨insert j X,by rw [card_insert_of_notMem hj,hc]; omega⟩,?_⟩
  intro r
  by_cases e : r = i
  · simp [bit,e,hi,h]
  by_cases t : r = j
  · simp [bit,t,hj,h.symm]
  simp [bit,e,t]

private theorem sum_bit (X : Word N) (Z : Layer N a) :
    ∑ i ∈ X, bit i Z = ((X ∩ Z.val).card : K) := by
  simp [bit]

private def rows (N a : ℕ) :=
  LinearMap.range ((layerBlock N a).map (Int.cast : ℤ → K)).vecMulLinear

private theorem row_mem (X : Layer N a) :
    (fun Z : Layer N a => ((a-1 : ℕ) : K) + ∑ i ∈ X.val, bit i Z) ∈ rows N a := by
  refine ⟨Pi.single X 1,?_⟩
  rw [vecMulLinear_apply,single_vecMul,one_smul]
  funext Z
  simp [layerBlock]

private theorem bit_diff (ha : 0 < a) (hN : a < N) (i j : Fin N) :
    (fun Z : Layer N a => bit i Z - bit j Z) ∈ rows N a := by
  by_cases h : i = j
  · subst j
    simp
    exact (rows N a).zero_mem
  obtain ⟨U,V,ht⟩ := swap_words ha hN h
  convert (rows N a).sub_mem (row_mem U) (row_mem V) using 1
  funext Z
  rw [Pi.sub_apply,add_sub_add_left_eq_sub,sum_bit,sum_bit,inter_comm,inter_comm V.val,
    ← sum_bit,← sum_bit,← sum_sub_distrib]
  simp [ht,sum_sub_distrib,bit]

private theorem cast_one {b : ℕ} (h : b % 2 ≠ 0) : (b : K) = 1 := by
  rw [← ZMod.natCast_mod b 2,show b%2 = 1 by omega,Nat.cast_one]

private theorem layer_features (ha : 0 < a) (hN : a < N) :
    (fun _ : Layer N a => (1 : K)) ∈ rows N a ∧
    (¬ (N%2 = 0 ∧ a%2 = 0) → ∀ i : Fin N, (fun Z : Layer N a => bit i Z) ∈ rows N a) := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq (show a ≤ (univ : Word N).card by simp; omega)
  have hrow (i : Fin N) :
      (fun Z : Layer N a => ((a-1 : ℕ) : K) + a * bit i Z) ∈ rows N a := by
    convert (rows N a).sub_mem (row_mem (⟨X,hx⟩ : Layer N a))
      ((rows N a).sum_mem (t := X) (fun j _ => bit_diff ha hN j i)) using 1
    funext Z
    simp only [Pi.sub_apply,Finset.sum_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,hx]
    ring
  have hall (Z : Layer N a) : ∑ i, bit i Z = (a : K) := by
    rw [sum_bit,univ_inter,Z.property]
  by_cases he : a%2 = 0
  · have h₀ : (a : K) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    have h₁ := cast_one (b := a-1) (by omega)
    constructor
    · simpa only [h₀,h₁,zero_mul,add_zero] using hrow ⟨0,by omega⟩
    intro hp i
    have hn := cast_one (b := N) (by omega)
    convert (rows N a).sum_mem (t := univ) (fun j _ => bit_diff ha hN i j) using 1
    funext Z
    simp only [Finset.sum_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hall,
      hn,h₀,one_mul,sub_zero]
  have h₀ : ((a-1 : ℕ) : K) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by omega))
  have h₁ := cast_one he
  have hb (i : Fin N) : (fun Z : Layer N a => bit i Z) ∈ rows N a := by
    simpa only [h₀,h₁,one_mul,zero_add] using hrow i
  refine ⟨?_,fun _ => hb⟩
  convert (rows N a).sum_mem (t := univ) (fun j _ => hb j) using 1
  funext Z
  simp only [Finset.sum_apply,hall,h₁]

/-- One direction is omitted when both the length and the weight are even. -/
def layerCost (N a : ℕ) := N - if N%2 = 0 ∧ a%2 = 0 then 1 else 0

abbrev Directions (N a : ℕ) := Fin (layerCost N a - 1) ⊕ Unit

theorem layer_compression (ha : 0 < a) (hN : a < N) :
    ∃ (L : Matrix (Directions N a) (Layer N a) (ZMod 2))
      (R : Matrix (Layer N a) (Directions N a) (ZMod 2)),
      L * (layerBlock N a).map (Int.cast : ℤ → ZMod 2) * R = 1 := by
  let n := layerCost N a - 1
  have hn : n < N := by unfold n layerCost; split <;> omega
  let j : Fin N := ⟨n,hn⟩
  let coord (i : Fin n) : Fin N := ⟨i.val,by omega⟩
  let d (X : Layer N a) := if h : N%2 = 0 ∧ a%2 = 0 then
    bit (⟨n+1,by unfold n layerCost; rw [ite_eq_left h]; omega⟩ : Fin N) X else 0
  let F : Matrix (Directions N a) (Layer N a) K :=
    of (Sum.elim (fun i X => bit (coord i) X - d X) (fun _ _ => 1))
  have hdiff (i : Fin n) : ∃ U V : Layer N a, ∀ t : Fin n,
      F (.inl t) U - F (.inl t) V = if t = i then 1 else 0 := by
    have hj (t : Fin n) : coord t ≠ j := by simp [coord,j,Fin.ext_iff]; omega
    obtain ⟨U,V,hs⟩ := swap_words ha hN (hj i)
    have hfix : d U = d V := by
      unfold d
      split
      next h =>
        apply sub_eq_zero.mp
        rw [hs]
        simp [coord,j,Fin.ext_iff]
        omega
      rfl
    refine ⟨U,V,fun t => ?_⟩
    simp only [F,of_apply,Sum.elim_inl,hfix,sub_sub_sub_cancel_right,hs,ite_eq_right (hj t),sub_zero]
    simp [coord,Fin.ext_iff]
  have hi : LinearIndependent K F.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have eq (X : Layer N a) : (∑ t : Fin n, g (.inl t) * F (.inl t) X) + g (.inr ()) = 0 := by
      simpa [Fintype.sum_sum_type,Finset.sum_apply,F] using congrFun hg X
    have zero (i : Fin n) : g (.inl i) = 0 := by
      obtain ⟨U,V,h⟩ := hdiff i
      have hz := congrArg₂ (· - ·) (eq U) (eq V)
      rw [add_sub_add_right_eq_sub,← sum_sub_distrib] at hz
      simpa only [← mul_sub,h,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,
          sub_zero] using hz
    rcases b with i|⟨⟩
    · exact zero i
    obtain ⟨X,_,hx⟩ := exists_subset_card_eq (show a ≤ (univ : Word N).card by simp; omega)
    simpa [zero] using eq ⟨X,hx⟩
  have hm (b : Directions N a) : F.row b ∈ rows N a := by
    rcases b with i|⟨⟩
    · change (fun X => bit (coord i) X - d X) ∈ _
      by_cases he : N%2 = 0 ∧ a%2 = 0
      · simp only [d,dite_eq_left he]
        exact bit_diff ha hN (coord i) ⟨n+1, by unfold n layerCost; rw [ite_eq_left he]; omega⟩
      simp only [d,dite_eq_right he,sub_zero]
      exact (layer_features ha hN).2 he _
    exact (layer_features ha hN).1
  change ∀ b, ∃ l, ((layerBlock N a).map (Int.cast : ℤ → K)).vecMulLinear l = F.row b at hm
  choose l hl using hm
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hi.rank_matrix)
  have ht : of l * (layerBlock N a).map (Int.cast : ℤ → K) = F := by
    ext i k
    exact congrFun (hl i) k
  exact ⟨of l,R,by rw [ht,hR]⟩

end SignMatrixThresholds
