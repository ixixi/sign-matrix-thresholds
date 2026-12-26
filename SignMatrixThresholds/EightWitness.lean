module

public import SignMatrixThresholds.EightCenter
public import SignMatrixThresholds.SharperBounds

/-! A witness with two off-diagonal inclusion blocks and one distinguished row. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Matrix Finset

/-- At length eight it suffices even to use the order-three truncation modulo sixteen. -/
theorem invariant_upper : MatrixBudget 8 4 242 := by
  rw [matrix_budget_iff]
  intro f hf
  obtain ⟨A,ha,hm,hr⟩ := precision_bound hf.1 hf.2.1 (by decide) (by decide) (by decide) 3
  refine ⟨A,ha,fun X Y => dvd_trans ?_ (hm X Y),hr.trans ?_⟩
  · decide
  · decide +kernel

/-- The integer exponent of the sign at weights a,b and intersection size u. -/
def exponent (a b u : ℕ) : ℕ :=
  if a = 4 ∧ b = 4 then u
  else if (a = 3 ∧ b = 4 ∨ a = 4 ∧ b = 3) ∧ u = 3 then 1
  else if a = b ∧ a ≠ 0 ∧ a ≠ 3 ∧ u = a then 1 else 0

def signs : Table := fun a b u => (-1)^exponent a b u

theorem signs_maximal : Maximal 8 4 signs := by
  have hc : contrast 4 (fun i => line 8 signs 4 4 (0+i)) = 16 := by
    simp [contrast,sum_range_succ,line,base,signs,exponent,Nat.choose]
  refine ⟨fun _ _ _ _ _ _ => Sign.pow (Or.inr rfl) _,?_,4,by decide,4,by decide,
    0,by decide,by rw [hc]; decide⟩
  intro a _ b _ h hh
  obtain ⟨rfl,rfl,rfl⟩ := location hh
  rw [hc]
  decide

/-- The empty row is retained. Other rows are subtracted from it and halved. -/
def subtractRows (A : Mat 8) : Mat 8 :=
  of fun X Y => if X = ∅ then A ∅ Y else (A ∅ Y - A X Y) / 2

def pattern : Table := fun a b u => if a = 0 then 1 else exponent a b u

private theorem sign_mod (u : ℕ) : (4 : ℤ) ∣ (-1)^u - (1-2*(u : ℤ)) := by
  induction u with
  | zero => simp
  | succ u ih => rw [pow_succ,Int.natCast_succ]; omega

theorem subtraction {A : Mat 8} (ha : Invariant A) (hm : Matches 2 A (matrix 8 signs)) :
    Invariant (subtractRows A) ∧
    (∀ X Y, (2 : ℤ) ∣ subtractRows A X Y - matrix 8 pattern X Y) ∧
    qrank (subtractRows A) ≤ qrank A := by
  have h₀ (Y : Word 8) : (4 : ℤ) ∣ 1 - A ∅ Y := by
    simpa [matrix,signs,exponent] using hm ∅ Y
  have hd (X Y : Word 8) :
      (4 : ℤ) ∣ A ∅ Y - A X Y - 2 * exponent X.card Y.card (X ∩ Y).card := by
    have h₁ := hm X Y
    simp only [matrix,of_apply,signs,show (2:ℤ)^2 = 4 by decide] at h₁
    have := sign_mod (exponent X.card Y.card (X ∩ Y).card)
    have := h₀ Y
    omega
  refine ⟨?_,?_,?_⟩
  · intro e X Y
    have h := ha e ∅ Y
    rw [map_empty] at h
    simp [subtractRows,h,ha e]
  · intro X Y
    simp only [subtractRows,matrix,pattern,of_apply,card_eq_zero]
    split
    · have := h₀ Y; omega
    · have := hd X Y; omega
  let L : Matrix (Word 8) (Word 8) ℚ := of fun X Z =>
    if X = ∅ then (if Z = ∅ then 1 else 0) else
      (if Z = ∅ then 1/2 else 0) - (if Z = X then 1/2 else 0)
  have he : (subtractRows A).map (Int.cast : ℤ → ℚ) = L * A.map Int.cast := by
    ext X Y
    have hv : (2:ℤ) ∣ A ∅ Y - A X Y := by have := hd X Y; omega
    by_cases hx : X = ∅
    · simp [L,mul_apply,subtractRows,hx]
    simp [L,mul_apply,subtractRows,hx,sub_mul,ite_mul,sum_sub_distrib,Int.cast_div_charZero hv]
    ring
  rw [qrank,he]
  exact rank_mul_le_right _ _

/-- Binomial coefficients for the normalized template, with a constant empty row. -/
def coeff (a b i : ℕ) : ℤ :=
  if width 8 a b < i then 0 else
  if a = 0 then if i = 0 then 1 else 0
  else if a = 3 ∧ b = 4 ∨ a = 4 ∧ b = 3 then if i = 3 then 1 else 0
  else if a ≠ b then 0
  else if a = 1 ∨ a = 4 then if i = 1 then 1 else 0
  else if a = 2 then if i = 2 then 1 else 0
  else if a = 5 then if i = 0 then -4 else if i = 1 then 3 else if i = 2 then -2 else if i = 3 then 1 else 0
  else if a = 6 then if i = 0 then 10 else if i = 1 then -4 else if i = 2 then 1 else 0
  else if a = 7 then if i = 0 then -6 else if i = 1 then 1 else 0
  else if a = 8 ∧ i = 0 then 1 else 0

private theorem coeff_support (a b : Weight 8) (i : ℕ) (h : coeff a b i ≠ 0) :
    onLayer 8 i a ∧ onLayer 8 i b := by
  unfold coeff at h
  unfold onLayer
  split at h
  · contradiction
  next hw => unfold width base at hw; omega

set_option maxHeartbeats 4000000 in
private theorem pattern_expansion (a b u : Weight 8) (hl : base 8 a b ≤ u.val)
    (hu : u.val ≤ min a.val b.val) :
    pattern a b u = ∑ i ∈ range 5, coeff a b i * u.val.choose i := by
  revert a b u
  simp only [sum_range_succ,sum_range_zero]
  decide +kernel

def perturbed (T : ZCoeff 8) : ZCoeff 8 :=
  fun i => of fun a b => coeff a b i + 2*T i a b

theorem normalized_representation {B : Mat 8} (hb : Invariant B)
    (hm : ∀ X Y, (2 : ℤ) ∣ B X Y - matrix 8 pattern X Y) :
    ∃ T : ZCoeff 8, Bounded (rational T) ∧
      Represents (B.map Int.cast) (rational (perturbed T)) := by
  let E := of fun X Y => (B X Y - matrix 8 pattern X Y)/2
  have he : Invariant E := by
    intro e X Y
    simp only [E,of_apply,hb e,matrix_invariant 8 pattern e]
  obtain ⟨T,ht⟩ := integer_representation he
  refine ⟨T,ht.1,?_,?_⟩
  · intro i a b hi
    by_contra h
    have h₁ : coeff a b i = 0 := by_contra fun hn => h (coeff_support a b i hn)
    have h₂ : T i a b = 0 := by
      by_contra hn
      exact h (ht.1 _ _ _ (by simpa [rational] using hn))
    simp [perturbed,rational,h₁,h₂] at hi
  intro a b X Y
  have hd : B X.val Y.val = matrix 8 pattern X.val Y.val + 2 * E X.val Y.val := by
    rw [show E X.val Y.val = (B X.val Y.val - matrix 8 pattern X.val Y.val)/2 from rfl,Int.mul_ediv_cancel' (hm _ _)]
    ring
  obtain ⟨hl,hu⟩ := intersection_bounds X.val Y.val
  rw [X.property,Y.property] at hl hu
  have hx := pattern_expansion a b (wt (X.val ∩ Y.val)) hl hu
  rw [map_apply,hd,Int.cast_add,Int.cast_mul,← map_apply (f := (Int.cast : ℤ → ℚ))
    (M := E),ht.2]
  simp only [matrix,of_apply,X.property,Y.property]
  unfold wt at hx
  simp only at hx
  rw [hx,Int.cast_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [rational,perturbed]
  ring

end SignMatrixThresholds.Eight
