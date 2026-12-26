module

public import SignMatrixThresholds.ExactTransition
public import Mathlib.Order.Interval.Finset.Fin

/-! Two diagonal constructions for short orders and for the full range of lengths. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N m : ℕ}

theorem identity_obstruction {D : Type} [Fintype D] [DecidableEq D]
    {Y A : Mat N} (w : D → Word N) (U : Word N)
    (he : ∀ i j, Y (w i) (w j) = 1 - 2 * (1 : Matrix D D ℤ) i j)
    (hr : ∀ i, Y U (w i) = 1) (hc : ∀ i, Y (w i) U = 1) (hu : Y U U = 1)
    (h : Matches 2 A Y) : Fintype.card D + 1 ≤ qrank A := by
  let v : D ⊕ Unit → Word N := Sum.elim w (fun _ => U)
  have hB (i j : D) : (4 : ℤ) ∣ 1 - 2 * (1 : Matrix D D ℤ) i j - A (w i) (w j) := by
    rw [← he]
    exact h _ _
  have hh (j : D ⊕ Unit) : (4 : ℤ) ∣ 1 - A U (v j) := by
    rcases j with j|⟨⟩
    · rw [← hr j]
      exact h _ _
    · rw [← hu]
      exact h _ _
  have ht (i : D) : (4 : ℤ) ∣ 1 - A (w i) U := by
    rw [← hc i]
    exact h _ _
  have hi : (1 : Matrix D D ℤ).map (Int.cast : ℤ → ZMod 2) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  have hle := rank_with_anchor (A.submatrix v v) 1 (1 : Matrix D D (ZMod 2)) 1
    (by rw [hi,one_mul,one_mul]) hB hh ht
  exact hle.trans (rank_submatrix_le (A.map (Int.cast : ℤ → ℚ)) v v)

private theorem maximal_alternating {f : Table} (hm : 0 < m) (hN : 2*m ≤ N)
    (hs : Signed N f) (hd : Divisible N m f) {k : ℕ}
    (he : ∀ u, f m m u = (-1)^(k+u)) : Maximal N m f := by
  have hb : base N m m = 0 := by unfold base; omega
  refine ⟨hs,hd,m,by omega,m,by omega,0,by unfold width; rw [hb]; omega,?_⟩
  have ht : Signs m (fun i => line N f m m (0+i)) := by
    intro i hi
    exact hs m (by omega) m (by omega) _ (by unfold width; rw [hb]; omega)
  have ha := (difference_bound ht).2.mpr (by
    intro i _
    simp [line,hb,he,pow_add,mul_comm])
  intro hz
  rw [hz,abs_zero] at ha
  exact (by positivity : (0 : ℤ) < 2^m).ne ha

def staircase : Table := fun a b u =>
  if a = b ∧ 0 < a then (-1)^(a-1+u) else 1

theorem staircase_maximal (hm : 0 < m) (hN : 2*m ≤ N) : Maximal N m staircase := by
  have hs : Signed N staircase := by
    intro a _ b _ i _
    unfold line staircase
    split
    · exact neg_one_pow_eq_or _ _
    · exact Or.inl rfl
  apply maximal_alternating hm hN hs _ (k := m-1) (by simp [staircase,hm])
  intro a ha b hb
  by_cases h : a = b ∧ 0 < a
  · apply windows_of_pattern (hs _ ha _ hb) hm (s := -1) (Or.inr rfl)
    intro i _
    simp only [line,staircase,ite_eq_left h,add_zero,pow_add]
    ring
  · apply windows_of_pattern (hs _ ha _ hb) hm (s := 1) (Or.inl rfl)
    intro i _
    simp [line,staircase,h]

theorem maximal_exists_iff (hm : 0 < m) : (∃ f, Maximal N m f) ↔ 2*m ≤ N := by
  constructor
  · rintro ⟨_,_,_,a,ha,b,hb,j,hj,_⟩
    have hi := (interior_width ha hb).mp (show m ≤ width N a b by omega)
    simp only [mem_Icc] at hi
    omega
  · exact fun hN => ⟨_,staircase_maximal hm hN⟩

abbrev Step (N : ℕ) := Σ i : Fin N, ↥(Iic i)

def stepWord (t : Step N) : Word N := insert t.2.val (Ioi t.1)

theorem card_step (N : ℕ) : Fintype.card (Step N) = N.choose 2 + N := by
  simp only [Step,Fintype.card_sigma,Fintype.card_coe,Fin.card_Iic,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.choose_two_right]

private theorem step_card (t : Step N) : (stepWord t).card = N - t.1.val := by
  have h : t.2.val ≤ t.1 := mem_Iic.mp t.2.property
  rw [stepWord,card_insert_of_notMem (by simp [not_lt.mpr h]),Fin.card_Ioi]
  omega

theorem staircase_entries (t u : Step N) :
    matrix N staircase (stepWord t) (stepWord u) = 1 - 2 * (1 : Matrix (Step N) (Step N) ℤ) t u := by
  have ht : 0 < (stepWord t).card := by rw [step_card]; omega
  by_cases h : t = u
  · subst u
    simp only [matrix,of_apply,staircase,ht,and_self,ite_true,inter_self,one_apply]
    rw [show (stepWord t).card - 1 + (stepWord t).card = 2*((stepWord t).card-1)+1 by omega,
      pow_succ,(even_two_mul _).neg_one_pow]
    norm_num
  rw [one_apply,ite_eq_right h]
  by_cases he : (stepWord t).card = (stepWord u).card
  · have hh : t.1 = u.1 := by
      rw [step_card,step_card] at he
      exact Fin.ext (by omega)
    rcases t with ⟨i,j⟩
    rcases u with ⟨k,l⟩
    change i = k at hh
    subst k
    have hj : j.val ≤ i := mem_Iic.mp j.property
    have hl : l.val ≤ i := mem_Iic.mp l.property
    have hne : j.val ≠ l.val := by
      intro heq
      exact h (congrArg (Sigma.mk i) (Subtype.ext heq))
    have hi : stepWord (N := N) ⟨i,j⟩ ∩ stepWord ⟨i,l⟩ = Ioi i := by
      rw [stepWord,stepWord,insert_inter_of_notMem (by simp [hne,not_lt.mpr hj]),
        inter_insert_of_notMem (by simp [not_lt.mpr hl]),inter_self]
    simp only [matrix,of_apply,staircase,ite_eq_left (And.intro he ht),hi]
    rw [stepWord, card_insert_of_notMem (by simp [not_lt.mpr hj])]
    simp [← two_mul,(even_two_mul _).neg_one_pow]
  · simp [matrix,staircase,he]

theorem staircase_lower {A : Mat N}
    (h : Matches 2 A (matrix N staircase)) :
    N.choose 2 + N + 1 ≤ qrank A := by
  have hr (i : Step N) : matrix N staircase ∅ (stepWord i) = 1 := by simp [matrix,staircase]
  have hc (i : Step N) : matrix N staircase (stepWord i) ∅ = 1 := by simp [matrix,staircase]
  rw [← card_step]
  exact identity_obstruction stepWord ∅ staircase_entries hr hc (by simp [matrix,staircase]) h

/-- On the two ends assign minus one to the diagonal alone. -/
def ends (N m : ℕ) : Table := fun a b u =>
  if a = m ∧ b = m then (-1)^(m+u)
  else if (a < m ∨ N-m < a) ∧ a = b ∧ u = a then -1 else 1

theorem ends_maximal (hm : 0 < m) (hN : 2*m ≤ N) : Maximal N m (ends N m) := by
  have hs : Signed N (ends N m) := by
    intro a _ b _ i _
    unfold line ends
    split
    · exact neg_one_pow_eq_or _ _
    · split <;> simp [Sign]
  apply maximal_alternating hm hN hs _ (k := m) (by simp [ends])
  intro a ha b hb
  by_cases hw : m ≤ width N a b
  · have hi := (interior_width ha hb).mp hw
    simp only [mem_Icc] at hi
    have hn : ¬(a < m ∨ N-m < a) := by omega
    by_cases h : a = m ∧ b = m
    · apply windows_of_pattern (hs _ ha _ hb) hm (s := -1) (Or.inr rfl)
      intro i _
      simp only [line,ends,ite_eq_left h,add_zero,pow_add]
      ring
    · apply windows_of_pattern (hs _ ha _ hb) hm (s := 1) (Or.inl rfl)
      intro i _
      simp [line,ends,h,hn]
  · exact fun _ hj => False.elim (hw (by omega))

private theorem pick_end (hN : 2*m ≤ N) (t : Pair (small N m)) :
    (pick t).card < m ∨ N-m < (pick t).card := by
  rcases t with t|t <;> have ht := (mem_filter.mp t.property).2
  · exact Or.inl ht
  · simp only [pick,Sum.elim_inr,card_compl,Fintype.card_fin]
    omega

private theorem pick_inj (hN : 2*m ≤ N) : Function.Injective (pick (s := small N m)) := by
  rintro (i|i) (j|j) h <;> have hi := (mem_filter.mp i.property).2 <;>
    have hj := (mem_filter.mp j.property).2
  · exact congrArg Sum.inl (Subtype.ext h)
  · have hc := congrArg card h
    simp only [pick,Sum.elim_inl,Sum.elim_inr,card_compl,Fintype.card_fin] at hc
    omega
  · have hc := congrArg card h
    simp only [pick,Sum.elim_inl,Sum.elim_inr,card_compl,Fintype.card_fin] at hc
    omega
  · exact congrArg Sum.inr (Subtype.ext (compl_injective h))

theorem edge_entries (hN : 2*m ≤ N) (i j : Pair (small N m)) :
    matrix N (ends N m) (pick i) (pick j) =
      1 - 2 * (1 : Matrix (Pair (small N m)) (Pair (small N m)) ℤ) i j := by
  have hi := pick_end hN i
  have hn : (pick i).card ≠ m := by omega
  by_cases h : i = j
  · subst j
    simp [matrix,ends,hn,hi]
  have ht : ¬((pick i).card = (pick j).card ∧ (pick i ∩ pick j).card = (pick i).card) := by
    rintro ⟨hc,he⟩
    have h₁ : pick i ∩ pick j = pick i := eq_of_subset_of_card_le inter_subset_left he.ge
    have h₂ : pick i ∩ pick j = pick j :=
      eq_of_subset_of_card_le inter_subset_right (he.trans hc).ge
    exact h (pick_inj hN (h₁.symm.trans h₂))
  simp [matrix,ends,hi,hn,ht,one_apply,h]

theorem edge_lower (hN : 2*m ≤ N) {A : Mat N}
    (h : Matches 2 A (matrix N (ends N m))) : 2 * volume N m + 1 ≤ qrank A := by
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (show m ≤ (univ : Word N).card by simp; omega)
  have hr (i : Pair (small N m)) : matrix N (ends N m) U (pick i) = 1 := by
    have hi := pick_end hN i
    simp [matrix,ends,hu,show (pick i).card ≠ m by omega,show N-m ≥ m by omega]
  have hc (i : Pair (small N m)) : matrix N (ends N m) (pick i) U = 1 := by
    have hi := pick_end hN i
    simp [matrix,ends,hu,show (pick i).card ≠ m by omega]
  have huu : matrix N (ends N m) U U = 1 := by
    simp [matrix,ends,hu,← two_mul,(even_two_mul _).neg_one_pow]
  have hle := identity_obstruction pick U (edge_entries hN) hr hc huu h
  simpa only [Pair,Fintype.card_sum,Fintype.card_coe,card_small,two_mul] using hle

theorem short_gap (hm : 0 < m) (hN : 2*m ≤ N) (hs : N < 4*m) :
    gap N m ≤ 2 * N.choose (m-1) ∧ 2 * N.choose (m-1) ≤ 2 * volume N m ∧
    N^2+3*N < 8*m*(N-m+1) := by
  have he := Nat.choose_succ_right_eq N (m-1)
  rw [Nat.sub_add_cancel hm] at he
  refine ⟨?_,?_,?_⟩
  · have h₁ : N.choose m ≤ 3 * N.choose (m-1) := by
      apply Nat.le_of_mul_le_mul_left _ hm
      linarith only [he, Nat.mul_le_mul_left (N.choose (m-1)) (show N-(m-1) ≤ 3*m by omega)]
    unfold gap
    omega
  · have hv : volume N m = volume N (m-1) + N.choose (m-1) := by
      unfold volume
      conv => lhs; rw [← Nat.sub_add_cancel hm,sum_range_succ]
    omega
  · linarith [Nat.mul_le_mul_left N (show N+1 ≤ 4*m by omega),
      Nat.mul_le_mul_left m (show N ≤ 2*(N-m) by omega)]

end SignMatrixThresholds
