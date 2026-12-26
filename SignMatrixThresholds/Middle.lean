module

public import SignMatrixThresholds.Witness

/-! An additional identity block inside the alternating layer. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset Matrix

variable {N m : ℕ}

/-- Rows and columns of weight 2m with even intersection with the anchor.
    The common part of the two families has size 2m-2. -/
theorem middle_block (hm : 0 < m) (hN : 4*m ≤ N) {U : Word N} (hu : U.card = 2*m) :
    ∃ (S : Word N) (X Z : ↥S → Word N), S.card = N-2*m-2 ∧
      (∀ i, (X i).card = 2*m ∧ matrix N (witness N m) (X i) U = 1) ∧
      (∀ j, (Z j).card = 2*m ∧ matrix N (witness N m) U (Z j) = 1) ∧
      ∀ i j, matrix N (witness N m) (X i) (Z j) = 1 - 2 * (1 : Matrix ↥S ↥S ℤ) i j := by
  obtain ⟨V,hvu,hv⟩ := exists_subset_card_eq (show 2*(m-1) ≤ U.card by omega)
  obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp (show 1 < Uᶜ.card by
    rw [card_compl,Fintype.card_fin]; omega)
  have hc' := mem_compl.mp hc
  have hd' := mem_compl.mp hd
  let S := Uᶜ \ {c,d}
  have hs : S.card = N-2*m-2 := by
    have hsub : ({c,d} : Word N) ⊆ Uᶜ := by
      intro x h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    unfold S
    rw [card_sdiff_of_subset hsub,card_compl,Fintype.card_fin,hu]
    simp [hcd]
  have hi (i : ↥S) : i.val ∉ U ∧ i.val ≠ c ∧ i.val ≠ d := by
    simpa only [S,mem_sdiff,mem_compl,mem_insert,mem_singleton,not_or] using i.property
  let W (a : Fin N) (i : ↥S) := insert i.val (insert a V)
  have hw (a : Fin N) (ha : a ∉ U) (i : ↥S) (hne : i.val ≠ a) :
      (W a i).card = 2*m ∧ matrix N (witness N m) (W a i) U = 1 := by
    have hav : a ∉ V := fun h => ha (hvu h)
    have hiv : i.val ∉ V := fun h => (hi i).1 (hvu h)
    have hcard : (W a i).card = 2*m := by
      simp [W,hne,hiv,hav,hv]
      omega
    have he : W a i ∩ U = V := by
      unfold W
      rw [insert_inter_of_notMem (hi i).1,insert_inter_of_notMem ha,inter_eq_left.mpr hvu]
    exact ⟨hcard, by simp [matrix,witness,hcard,hu,he,hv,(even_two_mul (m-1)).neg_one_pow]⟩
  have hx (i : ↥S) := hw c hc' i (hi i).2.1
  have hz (j : ↥S) := hw d hd' j (hi j).2.2
  refine ⟨S,W c,W d,hs,hx,fun j => ⟨(hz j).1,?_⟩,?_⟩
  · rw [witness_symm]
    exact (hz j).2
  intro i j
  have hcv : c ∉ V := fun h => hc' (hvu h)
  have hiv (k : ↥S) : k.val ∉ V := fun h => (hi k).1 (hvu h)
  have hcore : insert c V ∩ W d j = V := by
    have hno : c ∉ W d j := by simp [W,(hi j).2.1.symm,hcd,hcv]
    rw [insert_inter_of_notMem hno,inter_eq_left]
    exact (subset_insert _ _).trans (subset_insert _ _)
  simp only [matrix,of_apply,witness,(hx i).1,(hz j).1,and_self,ite_true,Matrix.one_apply]
  by_cases hij : i = j
  · subst i
    change (-1 : ℤ)^(insert j.val (insert c V) ∩ W d j).card = _
    rw [insert_inter_of_mem (show j.val ∈ W d j by simp [W]),hcore,
      card_insert_of_notMem (hiv _),hv,pow_succ,(even_two_mul (m-1)).neg_one_pow]
    norm_num
  · have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hno : i.val ∉ W d j := by simp [W,hne,(hi i).2.2,hiv i]
    change (-1 : ℤ)^(insert i.val (insert c V) ∩ W d j).card = _
    rw [insert_inter_of_notMem hno,hcore,hv,(even_two_mul (m-1)).neg_one_pow]
    simp [hij]

end SignMatrixThresholds
