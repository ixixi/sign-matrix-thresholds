module

public import SignMatrixThresholds.Windows
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Weight tables, simultaneous coordinate permutations and finite rank estimates. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset Matrix

/-- Binary words represented by their supports. -/
abbrev Word (N : ℕ) := Finset (Fin N)

/-- Integer square matrices indexed by binary words. -/
abbrev Mat (N : ℕ) := Matrix (Word N) (Word N) ℤ

/-- Entry as a function of two weights and the intersection size. -/
abbrev Table := ℕ → ℕ → ℕ → ℤ

def matrix (N : ℕ) (f : Table) : Mat N :=
  of fun X Y => f X.card Y.card (X ∩ Y).card

def Invariant {N : ℕ} (A : Mat N) : Prop :=
  ∀ (e : Equiv.Perm (Fin N)) X Y, A (X.map e.toEmbedding) (Y.map e.toEmbedding) = A X Y

theorem matrix_invariant (N : ℕ) (f : Table) : Invariant (matrix N f) := by
  intro e X Y
  simp [matrix, ← map_inter]

def base (N a b : ℕ) := a+b-N

def width (N a b : ℕ) := min a b - base N a b

def line (N : ℕ) (f : Table) (a b i : ℕ) := f a b (base N a b + i)

def Signed (N : ℕ) (f : Table) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N, Signs (width N a b) (line N f a b)

def Divisible (N m : ℕ) (f : Table) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N, Windows m (width N a b) (line N f a b)

/-- Nonzero family of contrasts whose common divisor is as large as possible. -/
def Maximal (N m : ℕ) (f : Table) : Prop :=
  Signed N f ∧ Divisible N m f ∧
  ∃ a ≤ N, ∃ b ≤ N, ∃ h, h + m ≤ width N a b ∧
    contrast m (fun i => line N f a b (h+i)) ≠ 0

/-- Divisibility description of a positive gcd, without an enumeration order. -/
def Common (N m : ℕ) (f : Table) (d : ℤ) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N, ∀ h, h + m ≤ width N a b →
    d ∣ contrast m (fun i => line N f a b (h+i))

theorem common_bound {N m : ℕ} {f : Table} (hs : Signed N f)
    {a b h : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hh : h+m ≤ width N a b)
    (hne : contrast m (fun i => line N f a b (h+i)) ≠ 0)
    {d : ℤ} (hd : Common N m f d) : |d| ≤ 2^m := by
  have he := hd a ha b hb h hh
  have hl := Int.natAbs_le_of_dvd_ne_zero he hne
  have hu := (difference_bound (m := m) (a := fun i => line N f a b (h+i))
    (fun i hi => hs _ ha _ hb _ (by omega))).1
  exact (show |d| ≤ |contrast m (fun i => line N f a b (h+i))| by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hl)).trans hu

theorem maximal_gcd {N m : ℕ} {f : Table} (hf : Maximal N m f) (d : ℤ) :
    Common N m f d ↔ d ∣ (2 : ℤ)^m := by
  obtain ⟨hs,hd,a,ha,b,hb,h,hh,hne⟩ := hf
  refine ⟨fun hc => ?_, fun hdiv a ha b hb h hh => hdiv.trans (hd a ha b hb h hh)⟩
  let D := contrast m (fun i => line N f a b (h+i))
  have bound : |D| ≤ 2^m := (difference_bound (m := m)
    (a := fun i => line N f a b (h+i)) (fun i hi => hs _ ha _ hb _ (by omega))).1
  have dvd := hd a ha b hb h hh
  have hc' := hc a ha b hb h hh
  change (2 : ℤ)^m ∣ D at dvd
  change d ∣ D at hc'
  rcases le_total 0 D with hD|hD
  · rw [abs_of_nonneg hD] at bound
    exact (le_antisymm bound (Int.le_of_dvd (lt_of_le_of_ne hD (Ne.symm hne)) dvd)) ▸ hc'
  · rw [abs_of_nonpos hD] at bound
    have e := le_antisymm bound (Int.le_of_dvd (neg_pos.mpr (lt_of_le_of_ne hD hne)) (dvd_neg.mpr dvd))
    rw [← e]; exact dvd_neg.mpr hc'

variable {N : ℕ}

theorem weight_le (X : Word N) : X.card ≤ N := by simpa using X.card_le_univ

theorem intersection_bounds (X Y : Word N) :
    base N X.card Y.card ≤ (X ∩ Y).card ∧ (X ∩ Y).card ≤ min X.card Y.card := by
  have h₁ := weight_le (X ∪ Y)
  have h₂ := card_union_add_card_inter X Y
  exact ⟨by unfold base; omega, le_min (card_le_card inter_subset_left)
    (card_le_card inter_subset_right)⟩

theorem signed_entries {f : Table} (hf : Signed N f) (X Y : Word N) :
    Sign (matrix N f X Y) := by
  obtain ⟨h₁,h₂⟩ := intersection_bounds X Y
  have h := hf _ (weight_le X) _ (weight_le Y) ((X ∩ Y).card - base N X.card Y.card)
    (by unfold width; omega)
  simpa [line, Nat.add_sub_of_le h₁, matrix] using h

/-- Congruence at precision j in the 2-adic filtration, on integer matrices. -/
def Matches (j : ℕ) (A Y : Mat N) : Prop :=
  ∀ X Z, (2 : ℤ)^j ∣ Y X Z - A X Z

noncomputable def qrank (A : Mat N) := (A.map (Int.cast : ℤ → ℚ)).rank

def small (N m : ℕ) : Finset (Word N) := univ.filter fun X => X.card < m

def volume (N m : ℕ) : ℕ := ∑ i ∈ range m, N.choose i

theorem card_small (N m : ℕ) : (small N m).card = volume N m := by
  have h : ∀ X ∈ small N m, X.card ∈ range m := by simp [small]
  have hg := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  rw [sum_const, smul_eq_mul, mul_one] at hg
  rw [← hg, volume]
  refine sum_congr rfl fun i hi => ?_
  have hfi : (small N m).filter (fun X => X.card = i) = powersetCard i (univ : Word N) := by
    ext X
    simp [small, mem_powersetCard]
    have := mem_range.mp hi
    omega
  simp [hfi, card_powersetCard]

theorem rank_add_le {I J : Type} [Fintype J] (A B : Matrix I J ℚ) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold rank
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,(add_mulVec A B v).symm⟩

end SignMatrixThresholds
