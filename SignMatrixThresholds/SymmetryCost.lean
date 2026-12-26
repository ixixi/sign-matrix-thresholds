module

public import SignMatrixThresholds.ShortLengths
public import SignMatrixThresholds.FreeLift
public import SignMatrixThresholds.SmallOrders

/-! Least uniform ranks with and without permutation symmetry of the approximant. -/

@[expose] public section
namespace SignMatrixThresholds
variable {N m r : ℕ}

/-- Only the input is required to be permutation-invariant. -/
def FreeBudget (N m r : ℕ) : Prop :=
  ∀ Y : Mat N, Invariant Y → (∀ X Z, Sign (Y X Z)) →
    (∀ f : Table, matrix N f = Y → ∀ d : ℤ, Common N m f d ↔ d ∣ (2 : ℤ)^m) →
      ∃ A : Mat N, Matches 2 A Y ∧ qrank A ≤ r

theorem free_iff :
    FreeBudget N m r ↔
    ∀ f : Table, Maximal N m f → ∃ A : Mat N, Matches 2 A (matrix N f) ∧ qrank A ≤ r := by
  constructor
  · intro h f hf
    apply h _ (matrix_invariant _ _) (signed_entries hf.1)
    intro g hg d
    exact (common_congr hg m d).trans (maximal_gcd hf d)
  · intro h Y hi hs hc
    obtain ⟨f,hf,rfl⟩ := (invariant_iff_table Y).mp ⟨hi,hs⟩
    exact h f ((maximal_iff_common hf).mpr (hc f rfl))

theorem free_of_invariant (h : MatrixBudget N m r) : FreeBudget N m r := by
  intro Y hi hs hd
  obtain ⟨A,_,ha,hr⟩ := h Y hi hs hd
  exact ⟨A,ha,hr⟩

theorem least_free (N m : ℕ) : ∃ r, IsLeast {r | FreeBudget N m r} r := by
  classical
  obtain ⟨r,hr⟩ := least_budget N m
  have he : ∃ r, FreeBudget N m r := ⟨r,free_of_invariant hr.1⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ h => Nat.find_min' he h⟩

theorem first_free (hN : 2 ≤ N) : IsLeast {r | FreeBudget N 1 r} (2^N) := by
  refine ⟨free_of_invariant (first_order_exact hN).1,?_⟩
  intro r hr
  obtain ⟨A,ha,hq⟩ := free_iff.mp hr _ (punctured_maximal hN)
  exact (punctured_full ha).symm.le.trans hq

theorem order_two_exact (hN : 4 ≤ N) :
    IsLeast {r | MatrixBudget N 2 r} ((N-1)*N+2) ∧
    IsLeast {r | FreeBudget N 2 r} ((N-1)*N+2-loss N) := by
  have hf : IsLeast {r | FreeBudget N 2 r} ((N-1)*N+2-loss N) := by
    constructor
    · apply free_iff.mpr
      intro f hh
      obtain ⟨A,ha,hr⟩ := second_free_upper (by omega) hh.1 hh.2.1
      exact ⟨A,ha,by omega⟩
    intro r hr
    obtain ⟨A,ha,hq⟩ := free_iff.mp hr _ (staircase_maximal (m := 2) (by omega) hN)
    have hl := packed_staircase (by omega) ha
    omega
  refine ⟨⟨?_,?_⟩,hf⟩
  · exact (matrix_budget_iff _ _ _).mpr fun _ h => second_order_upper (by omega) h.1 h.2.1
  intro r hr
  by_cases hn : N%2 = 0
  · obtain ⟨p,q,n,h⟩ := split_exists (by omega : 0 < N)
    obtain ⟨A,hi,ha,hq⟩ := (matrix_budget_iff _ _ _).mp hr _ (symmetry_maximal hN p)
    exact (invariant_forced hN hn h hi ha).trans hq
  simpa [loss,hn] using hf.2 (free_of_invariant hr)

theorem symmetry_cost (hN : 4 ≤ N) {s : ℕ} (hr : IsLeast {r | MatrixBudget N 2 r} r)
    (hs : IsLeast {s | FreeBudget N 2 s} s) : r = s + loss N := by
  have he := order_two_exact hN
  rw [hr.unique he.1,hs.unique he.2]
  have h : N ≤ (N-1)*N := by simpa using Nat.mul_le_mul_right N (by omega : 1 ≤ N-1)
  unfold loss
  split <;> omega

theorem order_two_cost (hN : 4 ≤ N) :
    ∃ r s, IsLeast {r | MatrixBudget N 2 r} r ∧ IsLeast {s | FreeBudget N 2 s} s ∧
      r = (N-1)*N+2 ∧ s = (N-1)*N+2-loss N ∧ r = s + loss N := by
  obtain ⟨hr,hs⟩ := order_two_exact hN
  exact ⟨_,_,hr,hs,rfl,rfl,symmetry_cost hN hr hs⟩

theorem free_crossing (hN : 2*m ≤ N) (hp : (m+1).Prime) :
    ∃ r, IsLeast {r | FreeBudget N m r} r ∧
      (r < gap N m ↔ 4 ≤ m ∧ 8*m*(N-m+1) < N^2+3*N) ∧
      (gap N m < r ↔ m ≤ 2 ∨ N^2+3*N ≤ 8*m*(N-m+1)) := by
  obtain ⟨r,hr⟩ := least_free N m
  obtain ⟨s,hs,h₁,h₂⟩ := all_orders_crossing hN hp
  have h := hr.2 (free_of_invariant hs.1)
  have hm : 0 < m := by have := hp.two_le;omega
  have ht : m ≠ 3 := by rintro rfl;exact (by decide : ¬ Nat.Prime (3+1)) hp
  by_cases ha : s < gap N m
  · exact ⟨r,hr,by omega,by omega⟩
  obtain ⟨f,hf,_,hl⟩ := obstruction_all hm hN (by omega)
  obtain ⟨A,ha,hq⟩ := free_iff.mp hr.1 f hf
  have hg := (hl A ha).trans_le hq
  exact ⟨r,hr,by omega,by omega⟩

theorem twelve_exact :
    IsLeast {r | MatrixBudget 12 2 r} 134 ∧ IsLeast {r | FreeBudget 12 2 r} 129 :=
  order_two_exact (by decide)

end SignMatrixThresholds
