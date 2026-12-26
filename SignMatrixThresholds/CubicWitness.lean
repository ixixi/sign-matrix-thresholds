module

public import SignMatrixThresholds.CubicCompression
public import SignMatrixThresholds.CubicWindows

/-! Combining the isolated exceptional window with ordinary staircase layers. -/

@[expose] public section
namespace SignMatrixThresholds.Binary
open Matrix Finset
variable {N : ℕ}

def omitted (N : ℕ) : Finset ℕ := {2,3,6,7,N-2,N-3,N-6,N-7}
def rest (N : ℕ) : Finset ℕ := Ico 1 N \ omitted N

theorem rest_iff {a : ℕ} : a ∈ rest N ↔ 1 ≤ a ∧ a < N ∧
    a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 6 ∧ a ≠ 7 ∧ a ≠ N-2 ∧ a ≠ N-3 ∧ a ≠ N-6 ∧ a ≠ N-7 := by
  simp only [rest,omitted,mem_sdiff,mem_Ico,mem_insert,mem_singleton,not_or,and_assoc]

abbrev near (N i a b : ℕ) := a=i ∧ b=i+4 ∨ N-a=i ∧ N-b=i+4
abbrev paired (N i a b : ℕ) := near N i a b ∨ near N i b a

def table (N : ℕ) : Table := fun a b u =>
  if a=b ∧ (a ∈ rest N ∨ a=N) then staircase a b u
  else if paired N 2 a b then if u-base N a b = 2 then -1 else 1
  else if paired N 3 a b then if u-base N a b = 1 ∨ u-base N a b = 2 then 1 else -1
  else 1

theorem symmetric (X Y : Word N) : matrix N (table N) X Y = matrix N (table N) Y X := by
  by_cases h : X.card = Y.card
  · simp only [matrix,of_apply,inter_comm X Y,h]
  simp [matrix,table,h,Ne.symm h,inter_comm X Y,paired,or_comm,base,add_comm]

theorem cubic_maximal (hN : 15 ≤ N) : Maximal N 3 (table N) := by
  have hs : Signed N (table N) := by
    intro a ha b hb i hi
    unfold line table
    split
    · exact (staircase_maximal (m := 3) (by decide) (by omega : 2*3 ≤ N)).1 a ha b hb i hi
    split_ifs <;> simp [Sign]
  refine ⟨hs,?_,4,by omega,4,by omega,0,by unfold width base;omega,?_⟩
  · intro a ha b hb
    by_cases h : a=b ∧ (a ∈ rest N ∨ a=N)
    · have he : line N (table N) a b = line N staircase a b := by
        funext i
        simp only [line,table,ite_eq_left h]
      rw [he]
      exact (staircase_maximal (m := 3) (by decide) (by omega : 2*3 ≤ N)).2.1 a ha b hb
    by_cases hx : paired N 2 a b
    · have : width N a b = 2 := by unfold paired near at hx;unfold width base;omega
      intro i hi;omega
    by_cases hy : paired N 3 a b
    · have : width N a b = 3 := by unfold paired near at hy;unfold width base;omega
      have ht := hs a ha b hb
      rw [this] at ht ⊢
      exact (three_words ht).mpr (Or.inr (by simp [line,table,h,hx,hy]))
    apply windows_of_pattern (hs _ ha _ hb) (by decide) (s := 1) (Or.inl rfl)
    intro i _
    simp [line,table,h,hx,hy]
  have h : 4 ∈ rest N := rest_iff.mpr (by omega)
  have he : base N 4 4 = 0 := by unfold base;omega
  simp [three_formula,line,table,h,staircase,he]

def leftSet : Left N → Word N := Sum.elim Subtype.val Subtype.val
def rightSet : Right N → Word N := Sum.elim Subtype.val Subtype.val
def sides {I : Type} (f : I → Word N) : Twice I → Word N := Sum.elim f (fun x => (f x)ᶜ)
def row : Rows N → Word N := Sum.elim (sides leftSet) (sides rightSet)
def col : Cols N → Word N := Sum.elim (sides rightSet) (sides leftSet)

theorem left_size (i : Twice (Left N)) :
    (sides leftSet i).card = 2 ∨ (sides leftSet i).card = 3 ∨
    (sides leftSet i).card = N-2 ∨ (sides leftSet i).card = N-3 := by
  rcases i with (i|i)|(i|i) <;> simp [sides,leftSet,card_compl,i.property]

theorem right_size (i : Twice (Right N)) :
    (sides rightSet i).card = 6 ∨ (sides rightSet i).card = 7 ∨
    (sides rightSet i).card = N-6 ∨ (sides rightSet i).card = N-7 := by
  rcases i with (i|i)|(i|i) <;> simp [sides,rightSet,card_compl,i.property]

private theorem compl_inter {i j} (X : Layer N i) (Y : Layer N j) (h : i+j ≤ N) :
    (X.valᶜ ∩ Y.valᶜ).card - base N (N-i) (N-j) = (X.val ∩ Y.val).card := by
  have he := card_union_add_card_inter X.val Y.val
  rw [X.property,Y.property] at he
  rw [← compl_union,card_compl,Fintype.card_fin]
  unfold base
  omega

set_option maxHeartbeats 1000000 in
private theorem corner_entries (hN : 15 ≤ N) (i : Twice (Left N)) (j : Twice (Right N)) :
    matrix N (table N) (sides leftSet i) (sides rightSet j) = 1 - 2 * corner N i j := by
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j)
  all_goals
    simp only [matrix,of_apply,sides,leftSet,rightSet,Sum.elim_inl,Sum.elim_inr,table,
      paired,near,corner,doubleBlock,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,twoSix,threeSeven,card_compl,Fintype.card_fin,
      i.property,j.property]
    try rw [compl_inter i j (by omega)]
    simp only [show N-(N-2)=2 by omega,show N-(N-3)=3 by omega,
      show N-(N-6)=6 by omega,show N-(N-7)=7 by omega,base,
      show 2+4=6 from rfl,show 3+4=7 from rfl,true_and,or_true,true_or,ite_true]
    omega

theorem inactive {X Y : Word N} (hn : ¬(X.card=Y.card ∧ (X.card ∈ rest N ∨ X.card=N)))
    (h₁ : ¬paired N 2 X.card Y.card) (h₂ : ¬paired N 3 X.card Y.card) :
    matrix N (table N) X Y = 1 := by
  simp only [matrix,of_apply,table,ite_eq_right hn,ite_eq_right h₁,ite_eq_right h₂]

theorem cubic_entries (hN : 15 ≤ N) (i : Rows N) (j : Cols N) :
    matrix N (table N) (row i) (col j) = 1 - 2 * blocks N i j := by
  rcases i with i|i <;> rcases j with j|j
  · exact corner_entries hN i j
  · have hi := left_size i
    have hj := left_size j
    simp only [row,col,Sum.elim_inl,Sum.elim_inr,blocks,fromBlocks_apply₁₂,
      Matrix.zero_apply,mul_zero,sub_zero]
    apply inactive
    · rw [rest_iff];omega
    all_goals unfold paired near;omega
  · have hi := right_size i
    have hj := right_size j
    simp only [row,col,Sum.elim_inl,Sum.elim_inr,blocks,fromBlocks_apply₂₁,
      Matrix.zero_apply,mul_zero,sub_zero]
    apply inactive
    · rw [rest_iff];omega
    all_goals unfold paired near;omega
  rw [symmetric]
  exact corner_entries hN j i

end SignMatrixThresholds.Binary

