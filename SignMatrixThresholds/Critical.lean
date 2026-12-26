module

public import SignMatrixThresholds.Transition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-! The critical ratio and the one-unit transition interval. -/

@[expose] public section

namespace SignMatrixThresholds

variable {N m : ℕ}

noncomputable def critical : ℝ := (1 - 1 / Real.sqrt 2) / 2

theorem critical_iff_full (hN : 2*m ≤ N) :
    ((m : ℝ) ≤ critical*N ↔ 8*m*(N-m) ≤ N^2) ∧
    (critical*N ≤ (m : ℝ) ↔ N^2 ≤ 8*m*(N-m)) := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : critical = (2 - Real.sqrt 2)/4 := by
    unfold critical
    have h : 0 < Real.sqrt 2 := by positivity
    field_simp
    linarith
  have hr : 2*(m : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 ≤ 2*(N : ℝ)-4*m := by linarith
  have hs' : 0 ≤ Real.sqrt 2 * N := by positivity
  have hx : (Real.sqrt 2 * (N : ℝ))^2 = 2*N^2 := by rw [mul_pow,hs]
  have hmn : m ≤ N := by omega
  rw [hc, ← Nat.cast_le (α := ℝ) (m := 8*m*(N-m)) (n := N^2),
      ← Nat.cast_le (α := ℝ) (m := N^2) (n := 8*m*(N-m))]
  simp only [Nat.cast_mul, Nat.cast_sub hmn, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · rw [show ((m : ℝ) ≤ (2-Real.sqrt 2)/4*N) ↔ Real.sqrt 2 * N ≤ 2*(N : ℝ)-4*m by
      constructor <;> intro <;> linarith, ← sq_le_sq₀ hs' hpos, hx]
    constructor <;> intro <;> linarith
  · rw [show ((2-Real.sqrt 2)/4*N ≤ (m : ℝ)) ↔ 2*(N : ℝ)-4*m ≤ Real.sqrt 2 * N by
      constructor <;> intro <;> linarith, ← sq_le_sq₀ hpos hs', hx]
    constructor <;> intro <;> linarith

theorem critical_iff (hN : 4*m ≤ N) :
    ((m : ℝ) ≤ critical*N ↔ 8*m*(N-m) ≤ N^2) ∧
    (critical*N ≤ (m : ℝ) ↔ N^2 ≤ 8*m*(N-m)) := by
  exact critical_iff_full (by omega)

theorem critical_transition (hn : 40 ≤ N) (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ((m : ℝ) ≤ critical*N → ∀ f : Table, Maximal N m f →
      ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A < gap N m) ∧
    (critical*N+1 ≤ (m : ℝ) → ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A : Mat N, Matches 2 A (matrix N f) → gap N m < qrank A) := by
  constructor
  · exact fun h _ hf => below_transition hn hm hN hp ((critical_iff hN).1.mp h) hf.1 hf.2.1
  intro h
  have he : critical*N ≤ ((m-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have ht := (critical_iff (show 4*(m-1) ≤ N by omega)).2.mp he
  apply above_transition (by omega) hN
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le hN
  rw [show m-1 = k by omega,show N-k = 4+3*k+t by omega, ht', hk] at ht
  rw [show N-m = 3*m+t by omega,ht',hk]
  linarith

theorem sign_residues : ((2 : ℤ) ∣ 1-(-1)) ∧ ¬ ((4 : ℤ) ∣ 1-(-1)) := by decide

theorem rank_crossing (hn : 40 ≤ N) (hm : 4 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ∃ r : ℕ, IsLeast {r | Budget N m r} r ∧
      ((m : ℝ) ≤ critical*N → r < gap N m) ∧
      (critical*N+1 ≤ (m : ℝ) → gap N m < r) := by
  obtain ⟨r,hr,_⟩ := threshold_bounds (by omega) hp hN
  obtain ⟨hb,ha⟩ := critical_transition hn hm hN hp
  refine ⟨r,hr,?_,?_⟩
  · intro h
    have hbud : Budget N m (gap N m-1) := by
      intro f hf
      obtain ⟨A,hi,he,hlt⟩ := hb h f hf
      exact ⟨A,hi,he,by omega⟩
    have hle := hr.2 hbud
    obtain ⟨A,_,_,hlt⟩ := hb h _ (witness_maximal (by omega) hN)
    omega
  · intro h
    obtain ⟨f,hf,_,ht⟩ := ha h
    obtain ⟨A,_,he,hle⟩ := hr.1 f hf
    exact (ht A he).trans_le hle

end SignMatrixThresholds
