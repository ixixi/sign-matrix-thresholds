module

public import SignMatrixThresholds.Incidence
public import SignMatrixThresholds.Upper

/-! A sign table with four incidence rectangles and one alternating layer. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset Matrix

variable {N m : ℕ}

abbrev hit (N m a b u : ℕ) : Prop :=
  (a < m ∧ m ≤ b ∧ b < 2*m ∧ u = a) ∨
  (N-a < m ∧ m ≤ N-b ∧ N-b < 2*m ∧ u = b)

def witness (N m : ℕ) : Table := fun a b u =>
  if a = 2*m ∧ b = 2*m then (-1)^u
  else if hit N m a b u ∨ hit N m b a u then -1 else 1

theorem witness_signed (N m : ℕ) : Signed N (witness N m) := by
  intro a _ b _ i _
  unfold line witness
  split
  · exact neg_one_pow_eq_or _ _
  · split <;> simp [Sign]

theorem witness_maximal (hm : 0 < m) (hN : 4*m ≤ N) : Maximal N m (witness N m) := by
  refine ⟨witness_signed _ _, ?_, 2*m, by omega, 2*m, by omega, 0,
    by unfold width base; omega, ?_⟩
  · intro a ha b hb
    by_cases hw : m ≤ width N a b
    · have hc := (interior_width ha hb).mp hw
      simp only [mem_Icc] at hc
      have hn (u : ℕ) : ¬(hit N m a b u ∨ hit N m b a u) := by unfold hit; omega
      by_cases h : a = 2*m ∧ b = 2*m
      · apply windows_of_pattern (witness_signed N m a ha b hb) hm (s := -1) (Or.inr rfl)
        intro i _
        simp [line,witness,h,pow_add,mul_comm]
      · apply windows_of_pattern (witness_signed N m a ha b hb) hm (s := 1) (Or.inl rfl)
        intro i _
        simp only [line,witness,ite_eq_right h,ite_eq_right (hn _),one_pow,mul_one]
    · exact fun j hj => False.elim (hw (by omega))
  · have hbase : base N (2*m) (2*m) = 0 := by unfold base; omega
    have he : (fun i => line N (witness N m) (2*m) (2*m) (0+i)) =
        (fun i => (-1 : ℤ)^i) := by funext i; simp [line,witness,hbase]
    rw [he]
    have hs : Signs m (fun i => (-1 : ℤ)^i) := fun i _ => neg_one_pow_eq_or _ _
    have habs := (difference_bound hs).2.mpr (by simp)
    intro hz
    rw [hz, abs_zero] at habs
    exact (by positivity : (0 : ℤ) < 2^m).ne habs

/-- The two copies are the layer family and its complement. -/
abbrev Pair (s : Finset (Word N)) := ↥s ⊕ ↥s

def pick {s : Finset (Word N)} : Pair s → Word N :=
  Sum.elim Subtype.val (fun X => X.valᶜ)

def doubleBlock {I J K : Type} [Zero K] (A : Matrix I J K) : Matrix (I ⊕ I) (J ⊕ J) K :=
  fromBlocks A 0 0 A

abbrev Row (N m : ℕ) := Pair (small N m) ⊕ Pair (band N m)
abbrev Col (N m : ℕ) := Pair (band N m) ⊕ Pair (small N m)

def rowWord : Row N m → Word N := Sum.elim pick pick
def colWord : Col N m → Word N := Sum.elim pick pick

def rectangles (N m : ℕ) : Matrix (Row N m) (Col N m) ℤ :=
  let P := doubleBlock (incidence ℤ N m)
  fromBlocks P 0 0 Pᵀ

theorem witness_symm (m : ℕ) (X Y : Word N) :
    matrix N (witness N m) X Y = matrix N (witness N m) Y X := by
  simp only [matrix, of_apply, witness, inter_comm X Y, and_comm, or_comm]

private theorem card_inter_left (X Y : Word N) :
    (X ∩ Y).card = X.card ↔ X ⊆ Y := by
  rw [← inter_eq_left]
  exact ⟨fun h => eq_of_subset_of_card_le inter_subset_left h.ge,
    fun h => congrArg card h⟩

private theorem cross (hN : 4*m ≤ N) (X : Pair (small N m)) (Y : Pair (band N m)) :
    matrix N (witness N m) (pick X) (pick Y) =
      1 - 2 * doubleBlock (incidence ℤ N m) X Y := by
  have hs (A : ↥(small N m)) : A.val.card < m := (mem_filter.mp A.property).2
  have hb (B : ↥(band N m)) : m ≤ B.val.card ∧ B.val.card < 2*m := (mem_filter.mp B.property).2
  rcases X with X|X <;> rcases Y with Y|Y <;> have hx := hs X <;> have hy := hb Y
  all_goals
    simp only [matrix,of_apply,pick,Sum.elim_inl,Sum.elim_inr,witness,hit,
      doubleBlock,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,incidence,card_compl,Fintype.card_fin]
  · have hxy := card_inter_left X.val Y.val
    simp only [← hxy]
    split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have hxy := card_inter_left Y.valᶜ X.valᶜ
    rw [inter_comm, compl_subset_compl, card_compl, Fintype.card_fin] at hxy
    simp only [← hxy]
    split_ifs <;> omega

private theorem small_pick (X : Pair (small N m)) :
    (pick X).card < m ∨ N - (pick X).card < m := by
  rcases X with X|X <;> have hx : X.val.card < m := (mem_filter.mp X.property).2
  · exact Or.inl hx
  · right
    simp [pick,card_compl]
    omega

private theorem band_pick (X : Pair (band N m)) (hN : 4*m ≤ N) :
    m ≤ (pick X).card ∧ m ≤ N - (pick X).card ∧ (pick X).card ≠ 2*m := by
  rcases X with X|X <;>
    have hx : m ≤ X.val.card ∧ X.val.card < 2*m := (mem_filter.mp X.property).2 <;>
    simp [pick,card_compl] <;> omega

theorem witness_entries (hN : 4*m ≤ N) (i : Row N m) (j : Col N m) :
    matrix N (witness N m) (rowWord i) (colWord j) = 1 - 2 * rectangles N m i j := by
  rcases i with i|i <;> rcases j with j|j
  · exact cross hN i j
  · have hi := small_pick i
    have hj := small_pick j
    simp only [rowWord,colWord,Sum.elim_inl,Sum.elim_inr,rectangles,fromBlocks_apply₁₂,
      matrix,of_apply,witness,hit,Matrix.zero_apply]
    split_ifs <;> omega
  · have hi := band_pick i hN
    have hj := band_pick j hN
    simp only [rowWord,colWord,Sum.elim_inl,Sum.elim_inr,rectangles,fromBlocks_apply₂₁,
      matrix,of_apply,witness,hit,Matrix.zero_apply]
    split_ifs <;> omega
  · rw [witness_symm]
    exact cross hN j i

theorem witness_anchor (hN : 4*m ≤ N) {U : Word N} (hu : U.card = 2*m) :
    (∀ i : Row N m, matrix N (witness N m) (rowWord i) U = 1) ∧
    (∀ j : Col N m, matrix N (witness N m) U (colWord j) = 1) ∧
    matrix N (witness N m) U U = 1 := by
  have h (X : Word N) (hx : X.card ≠ 2*m) : matrix N (witness N m) X U = 1 := by
    simp only [matrix,of_apply,witness,hit]
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact h (pick i) (by have := small_pick i; omega)
    · exact h (pick i) (band_pick i hN).2.2
  · rintro (j|j) <;> rw [witness_symm]
    · exact h (pick j) (band_pick j hN).2.2
    · exact h (pick j) (by have := small_pick j; omega)
  · simp [matrix,witness,hu,(even_two_mul m).neg_one_pow]

end SignMatrixThresholds
