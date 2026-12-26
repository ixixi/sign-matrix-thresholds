module

public import SignMatrixThresholds.EightFreeLift
public import SignMatrixThresholds.EightCenter
public import SignMatrixThresholds.EightDimsDefs
public import SignMatrixThresholds.Interpolation

/-! Binary rows and columns have degree at most three on the middle layer. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Matrix Finset Binary

private theorem choose_mem (X : Word 8) {i : ℕ} (hi : i ≤ 3) :
    (fun Z : Mid => (((X ∩ Z.val).card.choose i) : K)) ∈ V := by
  have he : (fun Z : Mid => (((X ∩ Z.val).card.choose i) : K)) =
      ∑ T ∈ powersetCard i X, mono T := by
    funext Z
    have ht : (powersetCard i X).filter (· ⊆ Z.val) = powersetCard i (X ∩ Z.val) := by
      ext T
      simp [mem_powersetCard,subset_inter_iff,and_assoc,and_comm]
    simp only [Finset.sum_apply,mono,← sum_filter,ht,sum_const,card_powersetCard,
      nsmul_eq_mul,mul_one]
  rw [he]
  exact V.sum_mem fun T hT =>
    Submodule.subset_span ⟨T,by rw [(mem_powersetCard.mp hT).2]; exact hi,rfl⟩

private theorem slice_mem (X : Word 8) (g : ℕ → ℤ)
    (h : X.card = 4 → ∀ u ≤ 4, g u = g (u%2)) :
    (fun Z : Mid => (g (X ∩ Z.val).card : K)) ∈ V := by
  by_cases hx : X.card = 4
  · have he (u : ℕ) (hu : u ≤ 4) :
        (g u : K) = (g 0 : K) + ((g 1 : K) - g 0) * (u : K) := by
      rw [h hx u hu,← ZMod.natCast_mod u 2]
      rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with h'|h' <;> simp [h']
    convert V.add_mem (V.smul_mem (g 0 : K) (choose_mem X (i := 0) (by decide)))
      (V.smul_mem ((g 1 : K) - g 0) (choose_mem X (i := 1) (by decide))) using 1
    funext Z
    have hl := (intersection_bounds X Z.val).2
    simpa using he (X ∩ Z.val).card (by omega)
  obtain ⟨c,_,he⟩ := binomial_interpolation g (base 8 X.card 4) (width 8 X.card 4)
  have hw : width 8 X.card 4 ≤ 3 := by unfold width base; omega
  let v (i : ℕ) (Z : Mid) := (((X ∩ Z.val).card.choose i) : K)
  have hv : (∑ i ∈ range (width 8 X.card 4 + 1), (c i : K) • v i) ∈ V := by
    refine V.sum_mem fun i hi => V.smul_mem _ (choose_mem X ?_)
    rw [mem_range] at hi
    omega
  convert hv using 1
  funext Z
  obtain ⟨hl,hu⟩ := intersection_bounds X Z.val
  rw [Z.property] at hl hu
  rw [he _ hl (by unfold width; omega)]
  simp [v]

theorem binary_support {f : Table} (hf : Maximal 8 4 f) (X : Word 8) :
    (fun Z : Mid => binary (matrix 8 f) X Z.val) ∈ V ∧
    (fun Z : Mid => binary (matrix 8 f) Z.val X) ∈ V := by
  obtain ⟨s,_,he⟩ := center hf
  have h (u : ℕ) (hu : u ≤ 4) : f 4 4 u = f 4 4 (u%2) := by
    rw [he _ hu,he _ (by omega)]
    interval_cases u <;> rfl
  constructor
  · convert slice_mem X
      (fun u => (1 - f X.card 0 0 * f 0 0 0 * f 0 4 0 * f X.card 4 u) / 2)
      (by intro hx u hu; rw [hx,h u hu]) using 1
    funext Z
    simp [binary,matrix,Z.property]
  convert slice_mem X
    (fun u => (1 - f 4 0 0 * f 0 0 0 * f 0 X.card 0 * f 4 X.card u) / 2)
    (by intro hx u hu; rw [hx,h u hu]) using 1
  funext Z
  simp [binary,matrix,Z.property,inter_comm]

end SignMatrixThresholds.Eight
