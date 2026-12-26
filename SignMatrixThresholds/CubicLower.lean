module

public import SignMatrixThresholds.CubicWitness

/-! An unrestricted rank obstruction at order three. -/

@[expose] public section
namespace SignMatrixThresholds
namespace Binary
open Matrix Finset
variable {N : ℕ}

private theorem row_outside (hN : 15 ≤ N) (i : Rows N) : (row i).card ∉ rest N := by
  rw [rest_iff]
  rcases i with i|i
  · have := left_size i
    simp only [row,Sum.elim_inl];omega
  have := right_size i
  simp only [row,Sum.elim_inr];omega

private theorem col_outside (hN : 15 ≤ N) (i : Cols N) : (col i).card ∉ rest N := by
  rcases i with i|i
  · exact row_outside hN (.inr i)
  exact row_outside hN (.inl i)

private theorem separate (hN : 15 ≤ N) {X Y : Word N}
    (hx : X.card ∈ rest N) (hy : Y.card ∉ rest N) : matrix N (table N) X Y = 1 := by
  rw [rest_iff] at hx hy
  apply inactive
  · omega
  all_goals unfold paired near;omega

private theorem anchor (hN : 15 ≤ N) (Y : Word N) : matrix N (table N) ∅ Y = 1 := by
  apply inactive
  · rw [card_empty,rest_iff];omega
  all_goals unfold paired near;rw [card_empty];omega

/-- Among the eight replaced weights, exactly four lose one dimension at even length. -/
theorem omitted_sum (hN : 15 ≤ N) :
    (∑ a ∈ omitted N, layerCost N a) + (if N%2 = 0 then 4 else 0) = 8*N := by
  unfold omitted
  iterate 7
    rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega)]
  rw [sum_singleton]
  by_cases hn : N%2 = 0
  · simp [layerCost,hn,show (N-2)%2 = 0 by omega,show (N-3)%2 = 1 by omega,
      show (N-6)%2 = 0 by omega,show (N-7)%2 = 1 by omega]
    omega
  simp [layerCost,hn]
  omega

theorem rest_sum (hN : 15 ≤ N) :
    (∑ a ∈ rest N, layerCost N a) + (if N%2 = 0 then N/2-5 else 0) = (N-9)*N := by
  have hs : omitted N ⊆ Ico 1 N := by
    intro a ha
    simp only [omitted,mem_insert,mem_singleton] at ha
    rw [mem_Ico]
    omega
  have he := sum_sdiff (f := layerCost N) hs
  have hu := omitted_sum hN
  have hl := layer_sum (N := N) (by omega) (N-1)
  rw [Nat.sub_add_cancel (by omega),← he,show N-1=N-9+8 by omega,add_mul] at hl
  unfold rest
  split_ifs at * <;> omega

def penalty (N : ℕ) := if N%2 = 0 then 4*N + (N/2-5) else 0

def rwrd : Rows N ⊕ Unit → Word N := Sum.elim row (fun _ => univ)
def cwrd : Cols N ⊕ Unit → Word N := Sum.elim col (fun _ => univ)

private theorem full_side (hN : 15 ≤ N) {X : Word N} (hx : X.card < N) :
    matrix N (table N) X univ = 1 := by
  apply inactive
  · rw [card_univ,Fintype.card_fin];omega
  all_goals unfold paired near;rw [card_univ,Fintype.card_fin];omega

private theorem entries (hN : 15 ≤ N) (i : Rows N ⊕ Unit) (j : Cols N ⊕ Unit) :
    matrix N (table N) (rwrd i) (cwrd j) = 1 - 2 * enlarged N i j := by
  have hrow (i : Rows N) : (row i).card < N := by
    rcases i with i|i
    · have := left_size i
      simp only [row,Sum.elim_inl];omega
    have := right_size i
    simp only [row,Sum.elim_inr];omega
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
  · exact cubic_entries hN i j
  · simpa [rwrd,cwrd,enlarged] using full_side hN (hrow i)
  · have hc : (col j).card < N := by
      rcases j with j|j
      · exact hrow (.inr j)
      exact hrow (.inl j)
    rw [symmetric]
    simpa [rwrd,cwrd,enlarged] using full_side hN hc
  simp only [rwrd,cwrd,Sum.elim_inr,matrix,table,staircase,of_apply,inter_self,card_univ,
    Fintype.card_fin,or_true,and_self,ite_true,show 0 < N by omega,enlarged,fromBlocks_apply₂₂,
    one_apply_eq]
  rw [show N-1+N=2*(N-1)+1 by omega,pow_succ,(even_two_mul _).neg_one_pow]
  norm_num

set_option synthInstance.maxSize 2048 in
theorem cubic_lower (hN : 15 ≤ N) {A : Mat N} (h : Matches 2 A (matrix N (table N))) :
    8*N.choose 2 + (N-9)*N + 2 ≤ qrank A + penalty N := by
  obtain ⟨L,R,he⟩ := enlarged_compress N
  have hs (a) (ha : a ∈ rest N) : 0 < a ∧ a < N := by rw [rest_iff] at ha;omega
  have hm (X : Word N) (hx : X.card ∈ rest N) (Y : Word N) (_ : Y.card ∈ rest N) :
      matrix N (table N) X Y = matrix N staircase X Y := by
    by_cases hi : X.card = Y.card
    · simp only [matrix,of_apply,table,ite_eq_left (And.intro hi (Or.inl hx))]
    have hx' := rest_iff.mp hx
    have h' : matrix N (table N) X Y = 1 := by
      apply inactive
      · omega
      all_goals unfold paired near;omega
    rw [h']
    simp [matrix,staircase,hi]
  have hr (i : Rows N ⊕ Unit) : (rwrd i).card ∉ rest N := by
    rcases i with i|i
    · exact row_outside hN i
    simp [rwrd,rest_iff]
  have hc (i : Cols N ⊕ Unit) : (cwrd i).card ∉ rest N := by
    rcases i with i|i
    · exact col_outside hN i
    simp [cwrd,rest_iff]
  have ht (X : Word N) (hx : X.card ∈ rest N) :
      (∀ i, matrix N (table N) (rwrd i) X = 1) ∧ (∀ j, matrix N (table N) X (cwrd j) = 1) ∧
        matrix N (table N) X ∅ = 1 ∧ matrix N (table N) ∅ X = 1 :=
    ⟨fun i => (symmetric _ _).trans (separate hN hx (hr i)),
      fun j => separate hN hx (hc j),(symmetric _ _).trans (anchor hN X),anchor hN X⟩
  have hl := extend_lower hs rwrd cwrd ∅ (enlarged N) L R he (entries hN)
    (fun i => (symmetric _ _).trans (anchor hN _)) (fun _ => anchor hN _) (anchor hN _) hm ht h
  rw [Fintype.card_sum,Fintype.card_unit] at hl
  have hp := sizes_count (by omega : 9 ≤ N)
  have hq := rest_sum hN
  unfold penalty
  split_ifs at * <;> omega

end Binary
end SignMatrixThresholds

