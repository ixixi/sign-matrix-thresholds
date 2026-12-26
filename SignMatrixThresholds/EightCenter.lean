module

public import SignMatrixThresholds.Tables

/-! At length eight, the only window of order four is on the middle layer. -/

@[expose] public section
namespace SignMatrixThresholds.Eight

theorem location {a b h : ℕ} (hh : h + 4 ≤ width 8 a b) : a = 4 ∧ b = 4 ∧ h = 0 := by
  unfold width base at hh
  omega

theorem center {f : Table} (hf : Maximal 8 4 f) :
    ∃ s : ℤ, Sign s ∧ ∀ u ≤ 4, f 4 4 u = s * (-1 : ℤ)^u := by
  obtain ⟨hs,hd,a,ha,b,hb,h,hh,hn⟩ := hf
  obtain ⟨rfl,rfl,rfl⟩ := location hh
  let g (i : ℕ) := line 8 f 4 4 (0+i)
  have hg : Signs 4 g := fun i hi => hs _ ha _ hb _ (by rw [zero_add]; exact hi)
  have he : (2 : ℤ)^4 ∣ contrast 4 g := hd _ ha _ hb 0 hh
  have hu := (difference_bound hg).1
  have heq : |contrast 4 g| = 2^4 := by
    apply le_antisymm hu
    apply Int.le_of_dvd (abs_pos.mpr (show contrast 4 g ≠ 0 from hn))
    rcases le_total 0 (contrast 4 g) with hx|hx
    · rw [abs_of_nonneg hx]; exact he
    · rw [abs_of_nonpos hx]; exact dvd_neg.mpr he
  refine ⟨g 0,hg 0 (by decide),?_⟩
  intro u hu
  rw [mul_comm]
  simpa [g,line,base] using (difference_bound hg).2.mp heq u hu

end SignMatrixThresholds.Eight
