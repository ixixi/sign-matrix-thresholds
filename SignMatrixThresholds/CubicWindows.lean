module

public import SignMatrixThresholds.SharperBounds

/-! At order three a nonconstant zero contrast survives only on a single window. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N k : ℕ} {a : ℕ → ℤ}

theorem three_formula (a : ℕ → ℤ) :
    contrast 3 a = a 0 - 3 * a 1 + 3 * a 2 - a 3 := by
  norm_num [contrast,sum_range_succ,Nat.choose];ring

theorem three_words (ha : Signs 3 a) :
    Windows 3 3 a ↔
      (a 0 = a 2 ∧ a 1 = a 3) ∨ (a 0 = a 3 ∧ a 1 = a 2) := by
  have he : Windows 3 3 a ↔ (8 : ℤ) ∣ a 0 - 3*a 1 + 3*a 2 - a 3 := by
    constructor
    · intro h
      simpa [three_formula] using h 0 (by decide)
    intro h i hi
    have : i=0 := by omega
    subst i
    simpa [three_formula] using h
  rw [he]
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 (by decide)
  have h₂ := ha 2 (by decide)
  have h₃ := ha 3 (by decide)
  unfold Sign at *
  omega

private theorem five_words (ha : Signs 4 a) (hd : Windows 3 4 a) :
    a 0 = a 2 ∧ a 1 = a 3 ∧ a 2 = a 4 := by
  have aux (j : ℕ) (hj : j ≤ 1) :
      (a j = a (j+2) ∧ a (j+1) = a (j+3)) ∨ (a j = a (j+3) ∧ a (j+1) = a (j+2)) := by
    exact (three_words (a := fun i => a (j+i)) (fun _ _ => ha _ (by omega))).mp
      (fun i hi => by simp only [← add_assoc];exact hd (j+i) (by omega))
  have h := aux 0 (by decide)
  have h' := aux 1 (by decide)
  norm_num at h h'
  omega

theorem cubic_period (ha : Signs k a) (hd : Windows 3 k a) (hk : 4 ≤ k) :
    ∀ i, i+2 ≤ k → a i = a (i+2) := by
  intro i hi
  let j := min i (k-4)
  have hx : j+4 ≤ k := by unfold j;omega
  have h := five_words (a := fun t => a (j+t)) (fun _ _ => ha _ (by omega))
    (fun t ht => by simp only [← add_assoc];exact hd (j+t) (by omega))
  rcases (show i=j ∨ i=j+1 ∨ i=j+2 by unfold j;omega) with e|e|e <;> rw [e]
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem cubic_example :
    ∃ f : ℕ → ℤ, Signs 3 f ∧ Windows 3 3 f ∧ contrast 3 f = 0 ∧ f 0 ≠ f 2 := by
  let f (i : ℕ) : ℤ := if i = 1 ∨ i = 2 then -1 else 1
  have h : Signs 3 f := fun _ _ => by unfold f; split <;> simp [Sign]
  exact ⟨f,h,(three_words h).mpr (Or.inr ⟨rfl,rfl⟩),by rw [three_formula];decide,by decide⟩

theorem cubic_data (ha : Signs k a) (hd : Windows 3 k a) (l : ℕ) :
    ∃ x y z : ℤ, (k < 2 → z = 0) ∧ (k < 1 → y = 0) ∧ (4 ≤ k → z = 0) ∧
      ∀ i ≤ k, (4 : ℤ) ∣ a i - (x + y * ↑(l+i) + z * ↑((l+i).choose 2)) := by
  by_cases hk : k < 2 ∨ ∀ i, i+2 ≤ k → a i = a (i+2)
  · let d := if k = 0 then 0 else a 1 - a 0
    refine ⟨a 0 - d*l,d,0,fun _ => rfl,fun h => by simp [d,show k=0 by omega],fun _ => rfl,?_⟩
    intro i hi
    rw [zero_mul,add_zero,Nat.cast_add,show a 0 - d*l + d * (l + (i:ℤ)) = a 0 + d*i by ring]
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => simp
      | 1 => simp [d,show k ≠ 0 by omega]
      | i+2 =>
        have he := hk.resolve_left (by omega) i hi
        have h₀ := ha 0 (by omega)
        have h₁ := ha 1 (by omega)
        have hh := ih i (by omega) (by omega)
        rw [← he,Nat.cast_add,Nat.cast_ofNat,mul_add]
        unfold Sign at *
        unfold d at *
        omega
  push Not at hk
  have ht : k ≤ 3 := by
    by_contra! h
    obtain ⟨i,hi,hne⟩ := hk.2
    exact hne (cubic_period ha hd h i hi)
  let z := a 2 - 2 * a 1 + a 0
  let y := a 1 - a 0 - z*l
  refine ⟨a 0 - y*l - z * l.choose 2,y,z,fun _ => by omega,fun _ => by omega,
    fun _ => by omega,?_⟩
  intro i hi
  suffices a i - (a 0 - y*l - z*l.choose 2 + y*↑(l+i) + z*↑((l+i).choose 2)) = 0 by rw [this];exact dvd_zero _
  have h3 : i = 3 → a 0 = a 3 ∧ a 1 = a 2 := by
    intro e
    have hk' : k=3 := by omega
    subst k
    obtain ⟨j,hj,hne⟩ := hk.2
    rcases (three_words ha).mp hd with h|h
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact False.elim (hne h.1)
      exact False.elim (hne h.2)
    exact h
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have h₂ : (l+2).choose 2 = (l+1)+(l+l.choose 2) := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_succ_succ,Nat.choose_one_right]
  have h₃ : (l+3).choose 2 = (l+2) + ((l+1)+(l+l.choose 2)) := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,h₂]
  rcases this with rfl|rfl|rfl|rfl <;>
    simp only [y,z,h₂,h₃,Nat.add_zero,Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] <;> try ring1
  obtain ⟨h,h'⟩ := h3 rfl
  rw [h,h'];ring
end SignMatrixThresholds
