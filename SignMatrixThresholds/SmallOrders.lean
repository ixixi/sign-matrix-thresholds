module

public import SignMatrixThresholds.AllOrders

/-! An obstruction common to all orders, and a sharp result at order one. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N : ℕ}

theorem simultaneous_lower (N : ℕ) :
    ∃ f : Table, Invariant (matrix N f) ∧
      (∀ m, 0 < m → 2*m ≤ N → Maximal N m f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → N.choose 2 + N + 1 ≤ qrank A :=
  ⟨staircase,matrix_invariant _ _,fun _ hm hN => staircase_maximal hm hN,
    fun _ h => staircase_lower h⟩

def punctured : Table := fun a b u =>
  if 0 < a ∧ a = b ∧ u = a then -1 else 1

theorem first_contrast (y : ℕ → ℤ) : contrast 1 y = y 0 - y 1 := by
  simp [contrast,sum_range_succ,sub_eq_add_neg]

theorem punctured_maximal (hN : 2 ≤ N) : Maximal N 1 punctured := by
  have hs : Signed N punctured := by
    intro a _ b _ i _
    unfold line punctured
    split <;> simp [Sign]
  have hb : base N 1 1 = 0 := by unfold base; omega
  refine ⟨hs,?_,1,by omega,1,by omega,0,by simp [width,hb],?_⟩
  · intro a ha b hb' j hj
    rw [first_contrast,pow_one]
    rcases hs a ha b hb' (j+0) (by omega) with e|e <;>
      rcases hs a ha b hb' (j+1) hj with t|t <;> rw [e,t] <;> decide
  rw [first_contrast]
  norm_num [line,hb,punctured]

theorem punctured_full {A : Mat N} (h : Matches 2 A (matrix N punctured)) :
    qrank A = 2^N := by
  have hcard : Fintype.card (Word N) = 2^N := by simp [Word]
  refine le_antisymm ((rank_le_card_width _).trans hcard.le) ?_
  let D := (univ : Finset (Word N)).erase ∅
  have hpos (i : ↥D) : 0 < i.val.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp i.property).1)
  have hd : Fintype.card D + 1 = 2^N := by
    rw [Fintype.card_coe,show D = _ from rfl,card_erase_add_one (mem_univ _),card_univ,hcard]
  rw [← hd]
  refine identity_obstruction (fun i : ↥D => i.val) ∅ ?_ ?_ ?_ (by simp [matrix,punctured]) h
  · intro i j
    by_cases e : i = j
    · subst j
      simp [matrix,punctured,(mem_erase.mp i.property).1]
    have hn : ¬ (i.val.card = j.val.card ∧ (i.val ∩ j.val).card = i.val.card) := by
      rintro ⟨hc,he⟩
      have h₁ : i.val ∩ j.val = i.val := eq_of_subset_of_card_le inter_subset_left he.ge
      have h₂ : i.val ∩ j.val = j.val := eq_of_subset_of_card_le inter_subset_right (he.trans hc).ge
      exact e (Subtype.ext (h₁.symm.trans h₂))
    simp [matrix,punctured,hn,one_apply,e]
  · intro i
    simp [matrix,punctured]
  · intro i
    simp [matrix,punctured,(hpos i).ne']

theorem first_order_exact (hN : 2 ≤ N) :
    IsLeast {r | MatrixBudget N 1 r} (2^N) := by
  constructor
  · intro Y hi _ _
    refine ⟨Y,hi,fun _ _ => by simp,(rank_le_card_width _).trans ?_⟩
    simp [Word]
  intro r hr
  obtain ⟨A,_,ha,hq⟩ := (matrix_budget_iff _ _ _).mp hr _ (punctured_maximal hN)
  exact (punctured_full ha).symm.le.trans hq

end SignMatrixThresholds
