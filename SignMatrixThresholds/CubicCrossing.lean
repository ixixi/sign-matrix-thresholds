module

public import SignMatrixThresholds.CubicLower
public import SignMatrixThresholds.CubicUpper

/-! A sharp transition without the prime-length hypothesis, and exact odd-length ranks. -/

@[expose] public section
namespace SignMatrixThresholds
open Finset
variable {N : ℕ}

def cubicCost (N : ℕ) := (N-1)*N + 2 + gap N 2 * 8

theorem cubic_identity (hN : 9 ≤ N) :
    cubicCost N = 8*N.choose 2 + (N-9)*N + 2 ∧ cubicCost N + 13*N = 5*N^2 + 2 := by
  have he : 2*N.choose 2 = (N-1)*N := by
    change Nat.factorial 2 * N.choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.descFactorial]
  have hl := Nat.choose_le_succ_of_lt_half_left (n := N) (r := 1) (by omega)
  rw [Nat.choose_one_right] at hl
  have hh : (N-1)*N+N = N^2 := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
  have hx : (N-9)*N+9*N=N^2 := by rw [← add_mul,Nat.sub_add_cancel (by omega),sq]
  simp only [cubicCost,gap,show 2-1=1 from rfl,Nat.choose_one_right]
  omega

theorem cubic_bounds (hN : 15 ≤ N) :
    ∃ r s, IsLeast {r | MatrixBudget N 3 r} r ∧ IsLeast {s | FreeBudget N 3 s} s ∧
      s ≤ r ∧ r ≤ cubicCost N ∧ cubicCost N ≤ s + Binary.penalty N := by
  obtain ⟨r,hr⟩ := least_budget N 3
  obtain ⟨s,hs⟩ := least_free N 3
  refine ⟨r,s,hr,hs,hs.2 (free_of_invariant hr.1),?_,?_⟩
  · apply hr.2
    apply (matrix_budget_iff _ _ _).mpr
    exact fun _ hf => cubic_lift (by omega) hf.1 hf.2.1
  obtain ⟨A,ha,hq⟩ := free_iff.mp hs.1 _ (Binary.cubic_maximal hN)
  rw [(cubic_identity (by omega : 9 ≤ N)).1]
  exact (Binary.cubic_lower hN ha).trans (Nat.add_le_add hq le_rfl)

theorem cubic_exact_odd (hN : 15 ≤ N) (hn : N%2 ≠ 0) :
    IsLeast {r | MatrixBudget N 3 r} (5*N^2-13*N+2) ∧
    IsLeast {s | FreeBudget N 3 s} (5*N^2-13*N+2) := by
  obtain ⟨r,s,hr,hs,h₁,h₂,h₃⟩ := cubic_bounds hN
  rw [Binary.penalty,ite_eq_right hn] at h₃
  have he := (cubic_identity (by omega : 9 ≤ N)).2
  have h : 13*N ≤ 5*N^2 := by nlinarith
  have ht : 5*N^2-13*N+2=r := by omega
  have hu : s=r := by omega
  rw [ht,← hu]
  exact ⟨hu.symm ▸ hr,hs⟩

theorem cubic_large (hN : 34 ≤ N) : cubicCost N < gap N 3 := by
  have hc := (cubic_identity (by omega : 9 ≤ N)).2
  have he : 2*N.choose 2 = (N-1)*N := by
    change Nat.factorial 2 * N.choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.descFactorial]
  have ht : 6*N.choose 3 = (N-2)*((N-1)*N) := by
    rw [show 6=Nat.factorial 3 from rfl,← Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.descFactorial]
  have h : cubicCost N + N.choose 2 < N.choose 3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [show 34+k-1=33+k by omega] at he ht
    rw [show 34+k-2=32+k by omega] at ht
    linarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]
  rw [gap,show 3-1=2 by decide]
  omega

theorem cubic_small (hN : 6 ≤ N) (hn : N ≤ 33) {s : ℕ} (hs : FreeBudget N 3 s) :
    gap N 3 < s := by
  by_cases h : N < 12
  · obtain ⟨A,ha,hq⟩ := free_iff.mp hs _ (staircase_maximal (m := 3) (by decide) hN)
    have hl := packed_staircase (by omega) ha
    have : gap N 3 + loss N < (N-1)*N + 2 := by interval_cases N <;> decide
    omega
  by_cases h' : N < 15
  · obtain ⟨A,ha,hq⟩ := free_iff.mp hs _ (combined_maximal (m := 3) (by decide) (by omega))
    have hl := combined_lower (by decide) (by omega) ha
    have : gap N 3 < 4*volume N 3 := by interval_cases N <;> decide
    omega
  obtain ⟨A,ha,hq⟩ := free_iff.mp hs _ (Binary.cubic_maximal (by omega))
  have hl := Binary.cubic_lower (by omega) ha
  have : gap N 3 + Binary.penalty N < 8*N.choose 2 + (N-9)*N + 2 := by
    interval_cases N <;> decide
  omega

theorem cubic_crossing (hN : 6 ≤ N) :
    ∃ r s, IsLeast {r | MatrixBudget N 3 r} r ∧ IsLeast {s | FreeBudget N 3 s} s ∧
      (r < gap N 3 ↔ 34 ≤ N) ∧ (s < gap N 3 ↔ 34 ≤ N) ∧
      (gap N 3 < r ↔ N ≤ 33) ∧ (gap N 3 < s ↔ N ≤ 33) := by
  by_cases h : 34 ≤ N
  · obtain ⟨r,s,hr,hs,h₁,h₂,_⟩ := cubic_bounds (by omega : 15 ≤ N)
    have h₃ := cubic_large h
    exact ⟨r,s,hr,hs,by omega,by omega,by omega,by omega⟩
  obtain ⟨r,hr⟩ := least_budget N 3
  obtain ⟨s,hs⟩ := least_free N 3
  have hl := cubic_small hN (by omega) hs.1
  have := hs.2 (free_of_invariant hr.1)
  exact ⟨r,s,hr,hs,by omega,by omega,by omega,by omega⟩

end SignMatrixThresholds
