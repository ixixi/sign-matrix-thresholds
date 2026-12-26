module

public import SignMatrixThresholds.EightWitness
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Triangular minors of the four low harmonic blocks at length eight. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Matrix Finset

/-- Twice the row multiplier. -/
private def left (j a : ℕ) : ℤ :=
  if j = 0 ∧ (a = 1 ∨ a = 5 ∨ a = 7) then 4
  else if j = 0 ∧ a = 4 ∨ j = 1 ∧ a = 3 then 1 else 2

/-- Twice the column multiplier. -/
private def right (j b : ℕ) : ℤ :=
  if j = 0 ∧ b % 2 = 1 ∨ (j = 1 ∨ j = 3) ∧ b = 4 ∨ j = 2 ∧ b = 3 then 1 else 2

private def factor (j a b i : ℕ) : ℤ :=
  if j ≤ i ∧ i ≤ width 8 a b then
    left j a * right j b * (8-i-j).choose (8-b-j) * (a-j).choose (i-j)
  else 0

private def fixedPart (j a b : ℕ) : ℤ :=
  ∑ i ∈ range 5, factor j a b i * coeff a b i

private def total (T : ZCoeff 8) (j : ℕ) (a b : Weight 8) : ℤ :=
  fixedPart j a b + ∑ i ∈ range 5, 2 * factor j a b i * T i a b

private theorem total_eq {T : ZCoeff 8}
    (hc : Bounded (rational (perturbed T))) (j : ℕ) (a b : Weight 8) :
    (total T j a b : ℚ) = (left j a : ℚ) *
      rawBlock (rational (perturbed T)) j a b * right j b := by
  rw [total,fixedPart,← sum_add_distrib,Int.cast_sum,rawBlock,of_apply,
    Finset.mul_sum,Finset.sum_mul]
  have hh : Ico j (8/2+1) ⊆ range 5 := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  rw [← sum_subset hh (by
    intro i hi he
    rw [mem_range] at hi
    rw [mem_Ico] at he
    simp [factor,show ¬j ≤ i by omega])]
  refine sum_congr rfl fun i hi => ?_
  have hj := (mem_Ico.mp hi).1
  by_cases hw : i ≤ width 8 a b
  · simp only [factor,ite_eq_left (And.intro hj hw),rational,perturbed,map_apply,of_apply,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have hz : rational (perturbed T) i a b = 0 := by
    by_contra h
    have := hc _ _ _ h
    unfold width base at hw
    unfold onLayer at this
    omega
  simp [factor,hw,hz]

private def modulus {n : ℕ} (x y : Fin n) : ℤ := if y ≤ x then 8 else 4
private def target {n : ℕ} (x y : Fin n) : ℤ := if x = y then 4 else 0

/-- The common denominator is four. Below and on the diagonal, check twice that modulus. -/
private abbrev Test {n : ℕ} (j : ℕ) (r c : Fin n → Weight 8) (omitTop : Bool) :=
  ∀ x y : Fin n, modulus x y ∣ fixedPart j (r x) (c y) - target x y ∧
    ∀ i : Fin 5, (omitTop = true ∧ i.val = 4 ∧ (r x).val = 4 ∧ (c y).val = 4) ∨
      modulus x y ∣ 2 * factor j (r x) (c y) i

set_option maxHeartbeats 4000000 in
private theorem cert0 : Test 0 ![3,4,0,1,2,5,6,7,8] ![4,3,0,1,2,5,6,7,8] true := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert0' : Test 0 ![4,0,1,2,5,6,7,8] ![3,0,1,2,5,6,7,8] false := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert1 : Test 1 ![3,4,1,2,5,6,7] ![4,3,1,2,5,6,7] true := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert1' : Test 1 ![4,1,2,5,6,7] ![3,1,2,5,6,7] false := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert2 : Test 2 ![3,5,2,6,4] ![4,5,2,6,3] false := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem cert3 : Test 3 ![4,5,3] ![3,5,4] false := by
  simp only [Test,fixedPart,sum_range_succ,sum_range_zero]
  decide +kernel

private theorem minor {T : ZCoeff 8} (hc : Bounded (rational (perturbed T)))
    {n j : ℕ} {r c : Fin n → Weight 8} {z : Bool}
    (h : Test j r c z) (hz : z = true → T 4 4 4 = 0) :
    n ≤ (rawBlock (rational (perturbed T)) j).rank := by
  let M : Matrix (Fin n) (Fin n) ℤ := of fun x y => total T j (r x) (c y) / 4
  have hm (x y : Fin n) : modulus x y ∣ total T j (r x) (c y) - target x y := by
    rw [total,add_sub_right_comm]
    apply dvd_add (h x y).1
    apply dvd_sum
    intro i hi
    rcases (h x y).2 ⟨i,mem_range.mp hi⟩ with ⟨he,hi',hr,hc'⟩|hd
    · have hr' : r x = 4 := Fin.ext hr
      have hc'' : c y = 4 := Fin.ext hc'
      change i = 4 at hi'
      rw [hi',hr',hc'',hz he,mul_zero]
      exact dvd_zero _
    exact dvd_mul_of_dvd_left hd _
  have hd (x y : Fin n) : (4 : ℤ) ∣ total T j (r x) (c y) := by
    have := hm x y
    unfold modulus target at this
    split_ifs at this <;> omega
  let D := M.map (Int.cast : ℤ → ZMod 2)
  have hu : D.IsUpperTriangular := by
    intro x y hy
    change y < x at hy
    have hh := hm x y
    rw [modulus,ite_eq_left hy.le,target,ite_eq_right hy.ne'] at hh
    simp only [D,M,map_apply,of_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hn : D.det ≠ 0 := by
    apply hu.det_ne_zero_iff.mpr
    intro x
    have hh := hm x x
    rw [modulus,ite_eq_left le_rfl,target,ite_eq_left rfl] at hh
    simp only [diag_apply,D,M,map_apply,of_apply,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hl := rank_of_compression M 1 D⁻¹ (by
    rw [one_mul]
    exact mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hn))
  let S := rawBlock (rational (perturbed T)) j
  let L : Matrix (Fin n) (Fin n) ℚ := diagonal fun x => (left j (r x) : ℚ)/4
  let R : Matrix (Fin n) (Fin n) ℚ := diagonal fun y => (right j (c y) : ℚ)
  have he : M.map (Int.cast : ℤ → ℚ) = L * S.submatrix r c * R := by
    ext x y
    simp only [L,R,M,S,mul_diagonal,diagonal_mul,submatrix_apply,map_apply,of_apply,
      Int.cast_div_charZero (hd x y),total_eq hc,Int.cast_ofNat]
    ring
  rw [he,Fintype.card_fin] at hl
  exact hl.trans ((rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)))

/-- Four maximal minors if the top coefficient is zero, otherwise two maximal
minors, two minors with one pivot removed, and the top harmonic degree. -/
theorem invariant_rank {T : ZCoeff 8} {B : Mat 8}
    (hb : Represents (B.map Int.cast) (rational (perturbed T))) : 242 ≤ qrank B := by
  have h₂ := minor hb.1 cert2 (by simp)
  have h₃ := minor hb.1 cert3 (by simp)
  rw [qrank,harmonic_rank hb]
  change 242 ≤ ∑ j ∈ range 5, mult 8 j * _
  simp only [sum_range_succ,sum_range_zero,show mult 8 0 = 1 by decide,
    show mult 8 1 = 7 by decide,show mult 8 2 = 20 by decide,show mult 8 3 = 28 by decide,
    show mult 8 4 = 14 by decide]
  by_cases h : T 4 4 4 = 0
  · have h₀ := minor hb.1 cert0 (fun _ => h)
    have h₁ := minor hb.1 cert1 (fun _ => h)
    omega
  have h₀ := minor hb.1 cert0' (by simp)
  have h₁ := minor hb.1 cert1' (by simp)
  have h₄ : 0 < (rawBlock (rational (perturbed T)) 4).rank := by
    let D := rawBlock (rational (perturbed T)) 4
    let r : Fin 1 → Weight 8 := fun _ => 4
    have hn : (D.submatrix r r).det ≠ 0 := by
      rw [det_fin_one,submatrix_apply]
      change rawBlock (rational (perturbed T)) 4 4 4 ≠ 0
      rw [rawBlock,of_apply,show Ico 4 (8/2+1) = {4} by decide,sum_singleton]
      norm_num [rational,perturbed,coeff,width,base,Nat.choose,h]
    have hr := rank_submatrix_le D r r
    rw [rank_of_det_ne_zero hn,Fintype.card_fin] at hr
    exact hr
  omega

theorem invariant_lower {A : Mat 8} (ha : Invariant A) (hm : Matches 2 A (matrix 8 signs)) :
    242 ≤ qrank A := by
  obtain ⟨hb,he,hq⟩ := subtraction ha hm
  obtain ⟨T,_,ht⟩ := normalized_representation hb he
  exact (invariant_rank ht).trans hq

theorem invariant_exact : IsLeast {r | MatrixBudget 8 4 r} 242 := by
  refine ⟨invariant_upper,?_⟩
  intro r hr
  obtain ⟨A,ha,hm,hq⟩ := (matrix_budget_iff _ _ _).mp hr _ signs_maximal
  exact (invariant_lower ha hm).trans hq

end SignMatrixThresholds.Eight
