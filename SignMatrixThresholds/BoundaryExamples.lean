module

public import SignMatrixThresholds.CubicCrossing

/-! A second composite window, and the reason to cap the precision parameter. -/

@[expose] public section
namespace SignMatrixThresholds

def exceptional (i : ℕ) : ℤ := if i = 2 ∨ i = 5 ∨ i = 6 then -1 else 1

theorem ninth_example : Signs 8 exceptional ∧ Windows 8 8 exceptional ∧
    contrast 8 exceptional = 0 ∧ exceptional 0 ≠ exceptional 2 := by
  have he : contrast 8 exceptional = 0 := by decide
  refine ⟨fun _ _ => by unfold exceptional;split <;> simp [Sign],?_,he,by decide⟩
  intro i hi
  have h : i=0 := by omega
  subst i
  simp [he]

theorem precision_cap_needed :
    Maximal 8 2 staircase ∧
      ∀ A : Mat 8, Matches 10 A (matrix 8 staircase) →
        4*volume 8 2 + (8-2*2+1)*Nat.choose 8 9 < qrank A := by
  refine ⟨staircase_maximal (by decide) (by decide),?_⟩
  intro A h
  have hh : Matches 2 A (matrix 8 staircase) :=
    fun X Y => dvd_trans (by decide : (2 : ℤ)^2 ∣ (2 : ℤ)^10) (h X Y)
  have hl := packed_staircase (by decide) hh
  change 58 ≤ qrank A + 3 at hl
  change 36 < qrank A
  omega

end SignMatrixThresholds
