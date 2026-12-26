module

public import SignMatrixThresholds.Tables

/-! The restriction of low-degree squarefree monomials to consecutive weight layers. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset Matrix

/-- All layers with weights in [m, 2m). -/
def band (N m : ℕ) : Finset (Word N) :=
  univ.filter fun X => m ≤ X.card ∧ X.card < 2*m

variable {N m : ℕ} {K : Type} [Field K]

/-- Mixed sizes on both sides. -/
def incidence (K : Type) [Zero K] [One K] (N m : ℕ) : Matrix (small N m) (band N m) K :=
  of fun A B => if A.val ⊆ B.val then 1 else 0

private theorem alternating_sum (X P A : Word N) (hAP : A.card < P.card) (c : K) :
    (∑ T ∈ P.powerset, (-1 : K)^T.card * (if A ⊆ X ∪ T then c else 0)) = 0 := by
  obtain ⟨i,hi,hiA⟩ := exists_mem_notMem_of_card_lt_card hAP
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase i P), ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  have hiT : i ∉ T := fun e => notMem_erase i P (mem_powerset.mp hT e)
  have he : A ⊆ X ∪ insert i T ↔ A ⊆ X ∪ T := by
    constructor
    · intro h x hx
      rcases mem_union.mp (h hx) with t|t
      · exact mem_union_left _ t
      · exact mem_union_right _ ((mem_insert.mp t).resolve_left fun he => hiA (he ▸ hx))
    · exact fun h => h.trans (union_subset_union (Subset.refl _) (subset_insert _ _))
  simp only [he, card_insert_of_notMem hiT, pow_succ]
  ring

/-- Vanishing on m layers propagates down to every smaller set. -/
theorem descend {g : ↥(small N m) → K}
    (hN : 2*m ≤ N+1)
    (hzero : ∀ X : Word N, m ≤ X.card → X.card < 2*m →
      (∑ A, if A.val ⊆ X then g A else 0) = 0) (X : Word N) (hx : X.card < m) :
    (∑ A, if A.val ⊆ X then g A else 0) = 0 := by
  let F (Y : Word N) := ∑ A, if A.val ⊆ Y then g A else 0
  change F X = 0
  induction h : m-X.card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    obtain ⟨P,hP,hcard⟩ := exists_subset_card_eq
      (show m ≤ Xᶜ.card by simp [card_compl]; omega)
    have hsum : (∑ T ∈ P.powerset, (-1 : K)^T.card * F (X ∪ T)) = 0 := by
      unfold F
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun A _ => alternating_sum X P A.val ?_ (g A)
      have hA := (mem_filter.mp A.property).2
      exact hcard.symm ▸ hA
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at hsum
    · simpa using hsum
    intro T hT hne
    have ht := mem_powerset.mp hT
    have hd : Disjoint X T := disjoint_left.mpr fun i hi e =>
      (mem_compl.mp (hP (ht e))) hi
    have he := card_union_of_disjoint hd
    have ht' := card_le_card ht
    have htpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    suffices F (X ∪ T) = 0 by rw [this, mul_zero]
    by_cases hlt : (X ∪ T).card < m
    · exact ih (m-(X ∪ T).card) (by omega) _ hlt rfl
    · exact hzero _ (by omega) (by omega)

/-- No characteristic restriction. -/
theorem incidence_independent (K : Type) [Field K] (hN : 2*m ≤ N+1) :
    LinearIndependent K (incidence K N m).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg A
  have hzero : ∀ X : Word N, m ≤ X.card → X.card < 2*m →
      (∑ B, if B.val ⊆ X then g B else 0) = 0 := by
    intro X hx hX
    let Y : ↥(band N m) := ⟨X,mem_filter.mpr ⟨mem_univ _,hx,hX⟩⟩
    have t := congrFun hg Y
    simpa [Finset.sum_apply, incidence, Y, mul_ite] using t
  induction h : A.val.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    have hh := descend hN hzero A.val (mem_filter.mp A.property).2
    rw [sum_eq_single A] at hh
    · simpa using hh
    · intro B _ hB
      by_cases he : B.val ⊆ A.val
      · have hlt : B.val.card < A.val.card := card_lt_card ⟨he,
          fun e => hB (Subtype.ext (Subset.antisymm he e))⟩
        exact (ite_eq_left he).trans (ih B.val.card (by omega) B rfl)
      · exact ite_eq_right he
    · simp

theorem incidence_split (K : Type) [Field K] (hN : 2*m ≤ N+1) :
    ∃ P : Matrix (band N m) (small N m) K, incidence K N m * P = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr (incidence_independent K hN).rank_matrix)

end SignMatrixThresholds
