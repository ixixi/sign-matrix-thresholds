module

public import SignMatrixThresholds.Tables

/-! An invariant integral approximant at every binary precision. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset Matrix

variable {N m j : ℕ}

/-- The truncated binomial expansion of s^u at 1. -/
def trunc (s : ℤ) (j u : ℕ) : ℤ :=
  ∑ i ∈ range (u+1), u.choose i • (if i < j then (s-1)^i else 0)

theorem trunc_subsets (s : ℤ) (j : ℕ) (Z : Word N) :
    trunc s j Z.card = ∑ I ∈ small N j, if I ⊆ Z then (s-1)^I.card else 0 := by
  unfold trunc
  rw [← sum_powerset_apply_card (fun i => if i < j then (s-1)^i else 0) (x := Z),
      ← sum_filter, ← sum_filter]
  congr 1
  ext I
  simp [small, and_comm]

theorem truncation {s : ℤ} (hs : Sign s) (j : ℕ) (Z : Word N) :
    (2 : ℤ)^j ∣ s^Z.card - trunc s j Z.card := by
  have h : (2 : ℤ) ∣ s-1 := by rcases hs with rfl|rfl <;> decide
  have he : s^Z.card = ∑ I ∈ Z.powerset, (s-1)^I.card := by
    simpa [prod_const] using (prod_one_add (f := fun _ => s-1) Z)
  rw [he, trunc, ← sum_powerset_apply_card (fun i => if i < j then (s-1)^i else 0) (x := Z),
      ← sum_sub_distrib]
  apply dvd_sum
  intro I _
  by_cases hi : I.card < j
  · simp [hi]
  rw [ite_eq_right hi, sub_zero]
  exact (pow_dvd_pow_of_dvd h j).trans (pow_dvd_pow _ (le_of_not_gt hi))

theorem interior_width {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    m ≤ width N a b ↔ a ∈ Icc m (N-m) ∧ b ∈ Icc m (N-m) := by
  simp only [width, base, mem_Icc]
  omega

/-- The first two signs determine the mode on a long line. -/
def mode (N : ℕ) (f : Table) (a b : ℕ) : ℤ :=
  line N f a b 0 * line N f a b 1

def phase (N : ℕ) (f : Table) (a b : ℕ) : ℤ :=
  mode N f a b ^ base N a b * line N f a b 0

theorem interior_formula {f : Table} (hs : Signed N f) (hd : Divisible N m f)
    (hm : 2 ≤ m) (hp : (m+1).Prime) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hw : m ≤ width N a b) :
    Sign (mode N f a b) ∧ ∀ u, base N a b ≤ u → u ≤ min a b →
      f a b u = phase N f a b * mode N f a b ^ u := by
  obtain ⟨s,ht,he⟩ := (windows_iff (hs _ ha _ hb) hm hp hw).mp (hd _ ha _ hb)
  have h0 := hs _ ha _ hb 0 (by omega)
  have hmode : mode N f a b = s := by
    rw [mode, he 1 (by omega), pow_one]
    rcases h0 with e|e <;> rw [e] <;> ring
  refine ⟨hmode.symm ▸ ht, fun u hu hu' => ?_⟩
  have h := he (u-base N a b) (by unfold width; omega)
  unfold phase
  rw [hmode]
  have h' : s ^ u = s ^ base N a b * s ^ (u-base N a b) := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  rw [h']
  unfold line at *
  rw [Nat.add_sub_of_le hu] at h
  rw [h]
  rcases ht.pow (base N a b) with e|e <;> rw [e] <;> ring

def core (N m j : ℕ) (f : Table) : Table := fun a b u =>
  if a ∈ Icc m (N-m) ∧ b ∈ Icc m (N-m) then phase N f a b * trunc (mode N f a b) j u
  else 0

def approx (N m j : ℕ) (f : Table) : Table := fun a b u =>
  if a ∈ Icc m (N-m) ∧ b ∈ Icc m (N-m) then core N m j f a b u else f a b u

theorem approx_matches {f : Table} (hs : Signed N f) (hd : Divisible N m f)
    (hm : 2 ≤ m) (hp : (m+1).Prime) (j : ℕ) :
    Matches j (matrix N (approx N m j f)) (matrix N f) := by
  intro X Y
  simp only [matrix, of_apply, approx]
  split
  next h =>
    obtain ⟨ht,he⟩ := interior_formula hs hd hm hp (weight_le X) (weight_le Y)
      ((interior_width (weight_le X) (weight_le Y)).mpr h)
    obtain ⟨h₁,h₂⟩ := intersection_bounds X Y
    rw [he _ h₁ h₂, core, ite_eq_left h, ← mul_sub]
    exact dvd_mul_of_dvd_right (truncation ht j (X ∩ Y)) _
  next => simp

private def leftFactor (X : Word N) (t : ℕ × Word N) : ℤ :=
  if t.1 = X.card ∧ t.2 ⊆ X then 1 else 0

private def rightFactor (m : ℕ) (f : Table) (t : ℕ × Word N) (Y : Word N) : ℤ :=
  if Y.card ∈ Icc m (N-m) ∧ t.2 ⊆ Y then
    phase N f t.1 Y.card * (mode N f t.1 Y.card - 1)^t.2.card
  else 0

private theorem factor_entry (m j : ℕ) (f : Table) (X Y : Word N) :
    (∑ t ∈ Icc m (N-m) ×ˢ small N j, leftFactor X t * rightFactor m f t Y) =
        matrix N (core N m j f) X Y := by
  rw [sum_product]
  simp only [matrix, of_apply, core]
  by_cases hx : X.card ∈ Icc m (N-m)
  · rw [sum_eq_single_of_mem X.card hx]
    · by_cases hy : Y.card ∈ Icc m (N-m)
      · rw [ite_eq_left ⟨hx,hy⟩, trunc_subsets, mul_sum]
        refine sum_congr rfl fun I _ => ?_
        by_cases h : I ⊆ X <;> by_cases k : I ⊆ Y <;>
          simp [leftFactor, rightFactor, hy, subset_inter_iff, h, k]
      · simp [leftFactor, rightFactor, hy]
    · intro a _ ha
      simp [leftFactor, ha]
  · rw [ite_eq_right (by simp [hx])]
    exact sum_eq_zero fun a ha => by simp [leftFactor, show a ≠ X.card from fun e => hx (e ▸ ha)]

theorem core_rank (hN : 2*m ≤ N) (j : ℕ) (f : Table) :
    qrank (matrix N (core N m j f)) ≤ (N-2*m+1) * volume N j := by
  let F := Icc m (N-m) ×ˢ small N j
  let L : Matrix (Word N) F ℚ := of fun X t => (leftFactor X t.val : ℚ)
  let R : Matrix F (Word N) ℚ := of fun t Y => (rightFactor m f t.val Y : ℚ)
  have he : (matrix N (core N m j f)).map (Int.cast : ℤ → ℚ) = L * R := by
    ext X Y
    rw [map_apply, ← factor_entry, ← sum_coe_sort, mul_apply]
    simp only [Int.cast_sum, Int.cast_mul, L, R, of_apply, F]
  rw [qrank, he]
  apply le_trans (rank_mul_le_left _ _)
  apply le_trans (rank_le_card_width _)
  rw [Fintype.card_coe, show F = _ from rfl, card_product, card_small, Nat.card_Icc]
  exact le_of_eq (by congr 1; omega)

private def edge (N m : ℕ) : Finset (Word N) :=
  small N m ∪ (small N m).image (fun X => Xᶜ)

private theorem edge_rank (A : Matrix (Word N) (Word N) ℚ)
    (h : ∀ X : Word N, X.card ∈ Icc m (N-m) → ∀ Y, A X Y = 0) :
    A.rank ≤ 2 * volume N m := by
  apply le_trans (rank_le_card_of_support_subset A (edge N m) ?_)
  · unfold edge
    apply le_trans (card_union_le _ _)
    have hi := card_image_le (s := small N m) (f := fun X => Xᶜ)
    rw [card_small] at hi ⊢
    omega
  rw [Function.support_subset_iff']
  intro X hx
  have hl : m ≤ X.card := le_of_not_gt fun hlt =>
    hx (mem_union_left _ (show X ∈ small N m by simp [small, hlt]))
  have hu : X.card ≤ N-m := by
    by_contra! hgt
    apply hx
    have hX := weight_le X
    exact mem_union_right _ (mem_image.mpr ⟨Xᶜ, by simp [small, card_compl]; omega,
      compl_compl _⟩)
  exact funext (h X (mem_Icc.mpr ⟨hl,hu⟩))

theorem approx_rank_from_core (m j : ℕ) (f : Table) :
    qrank (matrix N (approx N m j f)) ≤
      4 * volume N m + qrank (matrix N (core N m j f)) := by
  let R : Matrix (Word N) (Word N) ℚ := of fun X Y =>
    if X.card ∈ Icc m (N-m) then 0 else (matrix N f X Y : ℚ)
  let C : Matrix (Word N) (Word N) ℚ := of fun X Y =>
    if X.card ∈ Icc m (N-m) ∧ Y.card ∉ Icc m (N-m) then (matrix N f X Y : ℚ) else 0
  let B := (matrix N (core N m j f)).map (Int.cast : ℤ → ℚ)
  have he : (matrix N (approx N m j f)).map (Int.cast : ℤ → ℚ) = R + C + B := by
    ext X Y
    by_cases hx : X.card ∈ Icc m (N-m) <;> by_cases hy : Y.card ∈ Icc m (N-m) <;>
      simp [-mem_Icc, R, C, B, matrix, approx, core, hx, hy]
  have hr := edge_rank (m := m) R (by intro X hx Y; simp [-mem_Icc, R, hx])
  have hc := edge_rank (m := m) Cᵀ (by intro X hx Y; simp [-mem_Icc, C, hx])
  rw [rank_transpose] at hc
  rw [qrank, he]
  refine (rank_add_le _ _).trans (Nat.add_le_add ?_ le_rfl)
  apply le_trans (rank_add_le _ _)
  omega

theorem approx_rank (hN : 2*m ≤ N) (j : ℕ) (f : Table) :
    qrank (matrix N (approx N m j f)) ≤ 4 * volume N m + (N-2*m+1) * volume N j := by
  exact (approx_rank_from_core m j f).trans (Nat.add_le_add le_rfl (core_rank hN j f))

/-- The central cost has just one index for a weight, and the empty set is shared. -/
theorem upper_bound {f : Table} (hs : Signed N f) (hd : Divisible N m f)
    (hm : 2 ≤ m) (hp : (m+1).Prime) (hN : 2*m ≤ N) (j : ℕ) :
    ∃ A : Mat N, Invariant A ∧ Matches j A (matrix N f) ∧
      qrank A ≤ 4 * volume N m + (N-2*m+1) * volume N j :=
  ⟨matrix N (approx N m j f), matrix_invariant _ _, approx_matches hs hd hm hp j,
    approx_rank hN j f⟩

end SignMatrixThresholds
