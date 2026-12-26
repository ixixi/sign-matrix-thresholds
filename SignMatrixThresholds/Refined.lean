module

public import SignMatrixThresholds.Packing

/-! Sharper estimates for the uniform bound from the unused central layers. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N m : ℕ}

def spare (N m : ℕ) := Ico (2*m+1) (N-2*m+1)

def combined (N m : ℕ) : Table := fun a b =>
  if a ∈ spare N m ∨ b ∈ spare N m then staircase a b else witness N m a b

theorem combined_maximal (hm : 0 < m) (hN : 4*m ≤ N) : Maximal N m (combined N m) := by
  obtain ⟨hs,hd,_⟩ := staircase_maximal hm (show 2*m ≤ N by omega)
  obtain ⟨ht,he,_⟩ := witness_maximal hm hN
  refine ⟨?_,?_,2*m,by omega,2*m,by omega,0,by unfold width base; omega,?_⟩
  · intro a ha b hb
    by_cases h : a ∈ spare N m ∨ b ∈ spare N m
    · simpa only [Signs,Windows,line,combined,ite_eq_left h] using hs a ha b hb
    · simpa only [Signs,Windows,line,combined,ite_eq_right h] using ht a ha b hb
  · intro a ha b hb
    by_cases h : a ∈ spare N m ∨ b ∈ spare N m
    · simpa only [Signs,Windows,line,combined,ite_eq_left h] using hd a ha b hb
    · simpa only [Signs,Windows,line,combined,ite_eq_right h] using he a ha b hb
  have hbase : base N (2*m) (2*m) = 0 := by unfold base; omega
  have hw : (fun i => line N (combined N m) (2*m) (2*m) (0+i)) =
      (fun i => (-1 : ℤ)^i) := by funext i; simp [line,combined,spare,witness,hbase]
  rw [hw]
  have hs' : Signs m (fun i => (-1 : ℤ)^i) := fun i _ => neg_one_pow_eq_or _ _
  have habs := (difference_bound hs').2.mpr (by simp)
  intro hz
  rw [hz,abs_zero] at habs
  exact (by positivity : (0 : ℤ) < 2^m).ne habs

private theorem spare_exclusion (m N : ℕ) :
    (∀ i : Row N m, (rowWord i).card ∉ spare N m) ∧
    (∀ j : Col N m, (colWord j).card ∉ spare N m) := by
  have he {F : Finset (Word N)} (h : ∀ X ∈ F, X.card < 2*m) (i : Pair F) :
      (pick i).card ∉ spare N m := by
    rcases i with i|i <;> have := h _ i.property <;> simp [pick,spare,card_compl] <;> omega
  have hl (i : Pair (small N m)) := he (F := small N m)
    (fun _ h => by have := (mem_filter.mp h).2; omega) i
  have hh (i : Pair (band N m)) := he (F := band N m) (fun _ h => (mem_filter.mp h).2.2) i
  constructor
  · rintro (i|i)
    · exact hl i
    · exact hh i
  · rintro (i|i)
    · exact hh i
    · exact hl i

set_option synthInstance.maxSize 768 in
theorem combined_lower (hm : 0 < m) (hN : 4*m ≤ N) {A : Mat N}
    (h : Matches 2 A (matrix N (combined N m))) :
    4 * volume N m + (N-2*m-1) + (∑ a ∈ spare N m, layerCost N a) ≤ qrank A := by
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq
    (show 2*m ≤ (univ : Word N).card by simp; omega)
  obtain ⟨hr,hc,huu⟩ := witness_anchor hN hu
  obtain ⟨S,X,Z,hs,hx,hz,hxz⟩ := middle_block hm hN hu
  let w : Row N m ⊕ ↥S → Word N := Sum.elim rowWord X
  let v : Col N m ⊕ ↥S → Word N := Sum.elim colWord Z
  obtain ⟨L,R,hcpr⟩ := enlarged_compress hN S
  have hn : U.card ∉ spare N m := by simp [spare,hu]
  have hw (i) : (w i).card ∉ spare N m := by
    rcases i with i|i
    · exact (spare_exclusion _ _).1 i
    simp [w,spare,(hx i).1]
  have hv (j) : (v j).card ∉ spare N m := by
    rcases j with j|j
    · exact (spare_exclusion _ _).2 j
    simp [v,spare,(hz j).1]
  let Y := matrix N (combined N m)
  have old {P Q : Word N} (hp : P.card ∉ spare N m) (hq : Q.card ∉ spare N m) :
      Y P Q = matrix N (witness N m) P Q := by simp [Y,matrix,combined,hp,hq]
  have he (i j) : Y (w i) (v j) = 1 - 2 * enlarged m S i j := by
    rw [old (hw i) (hv j)]
    rcases i with i|i <;> rcases j with j|j
    · exact witness_entries hN i j
    · simpa [enlarged,w,v] using (witness_anchor hN (hz j).1).1 i
    · simpa [enlarged,w,v] using (witness_anchor hN (hx i).1).2.1 j
    · exact hxz i j
  have h₁ (i) : Y (w i) U = 1 := by
    rw [old (hw i) hn]
    rcases i with i|i
    · exact hr i
    · exact (hx i).2
  have h₂ (j) : Y U (v j) = 1 := by
    rw [old hn (hv j)]
    rcases j with j|j
    · exact hc j
    · exact (hz j).2
  have h₃ (P : Word N) (hp : P.card ∈ spare N m) (Q : Word N) (hq : Q.card ∉ spare N m) :
      Y Q P = 1 ∧ Y P Q = 1 := by
    have hne : P.card ≠ Q.card := fun e => hq (e ▸ hp)
    simp [Y,matrix,combined,hp,staircase,hne,hne.symm]
  have hs' : ∀ a ∈ spare N m, 0 < a ∧ a < N := by
    intro a ha
    have := mem_Ico.mp ha
    omega
  have hle := extend_lower hs' w v U (enlarged m S) L R hcpr he h₁ h₂
    ((old hn hn).trans huu)
    (fun P hp Q _ => by simp [Y,matrix,combined,hp])
    (fun P hp => ⟨fun i => (h₃ P hp _ (hw i)).1,fun j => (h₃ P hp _ (hv j)).2,
      (h₃ P hp _ hn).2,(h₃ P hp _ hn).1⟩) h
  have ht : Fintype.card (Target N m ⊕ ↥S) = 4 * volume N m + (N-2*m-2) := by
    simp only [Target,Pair,Fintype.card_sum,Fintype.card_coe,card_small,hs]
    omega
  rw [ht] at hle
  omega

theorem spare_sum (hm : 0 < m) (hN : 4*m ≤ N) :
    (∑ a ∈ spare N m, layerCost N a) + (if N%2 = 0 then (N-4*m)/2 else 0) = (N-4*m)*N := by
  have h₁ := layer_sum (N := N) (by omega) (2*m)
  have h₂ := layer_sum (N := N) (by omega) (N-2*m)
  rw [← sum_Ico_consecutive (layerCost N) (show 1 ≤ 2*m+1 by omega)
    (show 2*m+1 ≤ N-2*m+1 by omega)] at h₂
  rw [show N-2*m = 2*m + (N-4*m) by omega,add_mul] at h₂
  rw [← show N-2*m = 2*m + (N-4*m) by omega] at h₂
  unfold spare
  split_ifs at * <;> omega

theorem refined_bounds (hm : 2 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ∃ r, IsLeast {r | MatrixBudget N m r} r ∧
      4*volume N m + (N-2*m-1) + (∑ a ∈ spare N m, layerCost N a) ≤ r ∧
      r ≤ 4*volume N m + (N-2*m+1)*N := by
  obtain ⟨r,hr⟩ := least_budget N m
  obtain ⟨A,_,ha,hq⟩ := (matrix_budget_iff _ _ _).mp hr.1 _
    (combined_maximal (by omega) hN)
  refine ⟨r,hr,(combined_lower (by omega) hN ha).trans hq,hr.2 ?_⟩
  apply (matrix_budget_iff _ _ _).mpr
  intro f hf
  exact ⟨_,matrix_invariant _ _,approx_matches hf.1 hf.2.1 hm hp 2,
    affine_bound (by omega) (by omega) _⟩

end SignMatrixThresholds
