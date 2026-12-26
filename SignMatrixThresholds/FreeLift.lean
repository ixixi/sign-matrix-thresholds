module

public import SignMatrixThresholds.SymmetryWitness

/-! Removing one coordinate in each of two directions and sharing odd column weights. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N : ℕ}

def pixel (X : Word N) (i : Fin N) : ℤ := if i ∈ X then 1 else 0

def contrastSet (k l : Fin N) := ({k,l} : Word N)ᶜ

def interaction (k l : Fin N) (X Z : Word N) : ℤ :=
  ∑ i ∈ contrastSet k l, (pixel X i - pixel X k) * (pixel Z i - pixel Z l)

theorem centered_product (k l : Fin N) (X Z : Word N) :
    interaction k l X Z = ((X ∩ Z).card:ℤ) - X.card * pixel Z l - pixel X k * Z.card +
      N * (pixel X k * pixel Z l) := by
  have he (X : Word N) : ∑ i, pixel X i = (X.card:ℤ) := by simp [pixel]
  have hh : ∑ i, pixel X i * pixel Z i = ((X ∩ Z).card:ℤ) := by
    simp [pixel,inter_comm]
  rw [interaction,sum_subset (subset_univ _) (by
    intro i _ hi
    simp only [contrastSet,mem_compl,not_not,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp)]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,he,hh,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem interaction_zero (k l : Fin N) (X Z : Word N) (h : X.card ∉ Ico 1 N) :
    interaction k l X Z = 0 := by
  have hx : X = ∅ ∨ X = univ := by
    rcases eq_or_ne X ∅ with hc|hc
    · exact Or.inl hc
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
    right
    apply eq_of_subset_of_card_le (subset_univ _)
    simp only [card_univ,Fintype.card_fin]
    simp only [mem_Ico] at h
    omega
  rcases hx with rfl|rfl <;> simp [interaction,pixel]

theorem shared_affine_rank  (hn : N%2 = 0) (k l : Fin N) (hk : k ≠ l)
    (p q : ℕ → ℕ → ℤ) :
    ∃ A : Mat N, qrank A ≤ (N+1)+(N-1)*(N-2)+N/2 ∧ ∀ X Z,
      A X Z = p X.card Z.card + q X.card Z.card *
        (X.card * pixel Z l + interaction k l X Z +
          (if Z.card%2=1 then pixel X k else 0)) := by
  let E := Ico 1 N ×ˢ contrastSet k l
  let I := (Weight N ⊕ ↥E) ⊕ Fin (N/2)
  let L : Matrix (Word N) I ℤ := of fun X i => match i with
    | .inl (.inl a) => if a=wt X then 1 else 0
    | .inl (.inr t) => if t.val.1=X.card then pixel X t.val.2 - pixel X k else 0
    | .inr r => q X.card (2*r.val+1) * pixel X k
  let R : Matrix I (Word N) ℤ := of fun i Z => match i with
    | .inl (.inl a) => p a Z.card + q a Z.card * (a.val * pixel Z l)
    | .inl (.inr t) => q t.val.1 Z.card * (pixel Z t.val.2 - pixel Z l)
    | .inr r => if 2*r.val+1=Z.card then 1 else 0
  refine ⟨L*R,?_,?_⟩
  · change ((L*R).map (Int.castRingHom ℚ)).rank ≤ _
    rw [Matrix.map_mul]
    apply (rank_mul_le_left _ _).trans
    apply (rank_le_card_width _).trans
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,show E = _ from rfl,card_product,
      Nat.card_Ico,contrastSet,card_compl]
    simp [hk]
  intro X Z
  have ht : ∑ t : ↥E, L X (.inl (.inr t)) * R (.inl (.inr t)) Z =
      q X.card Z.card * interaction k l X Z := by
    simp only [L,R,of_apply]
    rw [sum_coe_sort E (fun t : ℕ × Fin N => (if t.1=X.card then pixel X t.2 - pixel X k else 0) *
        (q t.1 Z.card * (pixel Z t.2 - pixel Z l))),show E = _ from rfl,sum_product]
    by_cases hx : X.card ∈ Ico 1 N
    · rw [sum_eq_single_of_mem X.card hx]
      · rw [interaction,Finset.mul_sum]
        exact sum_congr rfl fun i _ => by simp;ring
      intro a _ ha
      simp [ha]
    rw [interaction_zero k l X Z hx,mul_zero]
    exact sum_eq_zero fun a ha => by simp [show a ≠ X.card by rintro rfl;contradiction]
  have hu : ∑ r : Fin (N/2), L X (.inr r) * R (.inr r) Z =
      q X.card Z.card * (if Z.card%2=1 then pixel X k else 0) := by
    by_cases hz : Z.card%2=1
    · have hb := weight_le Z
      let r : Fin (N/2) := ⟨Z.card/2,by omega⟩
      have he : 2*r.val+1 = Z.card := by unfold r;dsimp;omega
      rw [sum_eq_single_of_mem r (mem_univ _)]
      · simp [L,R,hz,he]
      intro t _ ht
      have hn : 2*t.val+1 ≠ Z.card := fun e => ht (Fin.ext (by omega))
      simp [R,hn]
    rw [ite_eq_right hz,mul_zero]
    exact sum_eq_zero fun t _ => by simp [R,show 2*t.val+1 ≠ Z.card by omega]
  rw [mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,ht,hu]
  rw [sum_eq_single_of_mem (wt X) (mem_univ _)]
  · simp [L,R,wt];split_ifs <;> ring
  intro a _ ha
  simp [L,ha]


theorem free_affine_lift (hN : 2 ≤ N) (hn : N%2 = 0) (p q : ℕ → ℕ → ℤ)
    (hq : ∀ a b, 2 ∣ q a b) :
    ∃ A : Mat N, qrank A + loss N ≤ (N-1)*N+2 ∧
      Matches 2 A (matrix N (fun a b u => p a b + q a b * u)) := by
  let k : Fin N := ⟨0,by omega⟩
  let l : Fin N := ⟨1,by omega⟩
  obtain ⟨A,hr,he⟩ := shared_affine_rank hn k l (by simp [k,l]) p q
  refine ⟨A,?_,?_⟩
  · rw [loss,ite_eq_left hn]
    have hx : (N-1)*N=(N-1)*(N-2)+2*(N-1) := by
      rw [mul_comm 2,← mul_add,Nat.sub_add_cancel hN]
    omega
  intro X Z
  rw [he,matrix,of_apply,centered_product]
  have hd : 2 ∣ (Z.card:ℤ) - N * pixel Z l -
      (if Z.card%2=1 then 1 else 0) := by
    have ht : 2 ∣ (N:ℤ) := by omega
    have := dvd_mul_of_dvd_left ht (pixel Z l)
    split_ifs <;> omega
  have hh := dvd_mul_of_dvd_right hd (pixel X k)
  convert mul_dvd_mul (hq X.card Z.card) hh using 1
  · norm_num
  split_ifs <;> ring

theorem second_free_upper (hN : 2 ≤ N) {f : Table} (hs : Signed N f) (hd : Divisible N 2 f) :
    ∃ A : Mat N, Matches 2 A (matrix N f) ∧ qrank A + loss N ≤ (N-1)*N+2 := by
  by_cases hn : N%2 = 0
  swap
  · obtain ⟨A,_,ha,hr⟩ := second_order_upper hN hs hd
    exact ⟨A,ha,by simpa [loss,hn]⟩
  have h (a b : ℕ) : ∃ c s : ℤ, Sign s ∧ (a ≤ N → b ≤ N →
      ∀ u, base N a b ≤ u → u ≤ min a b → f a b u = c*s^u) := by
    by_cases ha : a ≤ N ∧ b ≤ N
    · obtain ⟨c,s,ht,he⟩ := two_pattern hs hd ha.1 ha.2
      exact ⟨c,s,ht,fun _ _ => he⟩
    exact ⟨1,1,Or.inl rfl,fun h₁ h₂ => False.elim (ha ⟨h₁,h₂⟩)⟩
  choose c s ht he using h
  let q (a b : ℕ) := c a b * (s a b - 1)
  have hq (a b : ℕ) : 2 ∣ q a b :=
    dvd_mul_of_dvd_right (by rcases ht a b with h|h <;> rw [h] <;> decide) _
  obtain ⟨A,hr,ha⟩ := free_affine_lift hN hn c q hq
  refine ⟨A,?_,hr⟩
  intro X Y
  obtain ⟨hl,hu⟩ := intersection_bounds X Y
  have hh := dvd_mul_of_dvd_left (truncation (ht X.card Y.card) 2 (X ∩ Y)) (c X.card Y.card)
  rw [trunc_two] at hh
  convert dvd_add hh (ha X Y) using 1
  simp only [matrix,of_apply,he _ _ (weight_le X) (weight_le Y) _ hl hu,q]
  ring

end SignMatrixThresholds
