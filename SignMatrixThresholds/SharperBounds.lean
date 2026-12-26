module

public import SignMatrixThresholds.InteriorDegree
public import SignMatrixThresholds.Refined
public import SignMatrixThresholds.SymmetryCost

/-! Counting the harmonic degrees below the precision and the remaining edge ranks. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N m t : ℕ}

def tailCost (N m t : ℕ) :=
  ∑ i ∈ Ico (t+1) (N/2+1), mult N i * (m-i)

def cost (N m t : ℕ) := (N-2*t+1)*N.choose t + 2*volume N t + 4*tailCost N m t

private theorem mult_count (h : 2*m ≤ N) :
    ∑ i ∈ range (m+1), mult N i * (m-i) = volume N m := by
  induction m with
  | zero => simp [volume]
  | succ m ih =>
    rw [sum_range_succ,Nat.sub_self,mul_zero,add_zero]
    have hh : volume N (m+1) = volume N m + N.choose m := sum_range_succ _ _
    rw [hh,← ih (by omega),← mult_sum (by omega : 2*m ≤ N),← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show m+1-i=m-i+1 by omega,mul_add,mul_one]

theorem tail_count (hm : 2*m ≤ N) (ht : t ≤ m) :
    tailCost N m t + (volume N t + (m-t)*N.choose t) = volume N m := by
  have h : 2*t ≤ N := by omega
  have he : ∑ i ∈ range (N/2+1), mult N i * (m-i) = volume N m := by
    rw [← mult_count hm]
    symm
    exact sum_subset (range_mono (by omega)) fun i _ hi => by
      rw [mem_range] at hi
      rw [Nat.sub_eq_zero_of_le (by omega : m ≤ i),mul_zero]
  rw [← he,add_comm,← sum_range_add_sum_Ico _ (by omega : t+1 ≤ N/2+1)]
  congr 1
  rw [← mult_count h,← mult_sum h,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [mul_comm (m-t),← mul_add,show t-i+(m-t)=m-i by omega]

theorem tail_zero (ht : m ≤ t) : tailCost N m t = 0 :=
  sum_eq_zero fun i hi => by
    have := mem_Ico.mp hi
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ i),mul_zero]

private theorem mult_low (ht : 2*t ≤ N) :
    ∑ i ∈ range (t+1), mult N i * (N-2*i+1) =
      (N-2*t+1)*N.choose t + 2*volume N t := by
  rw [← mult_count ht,← mult_sum ht,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show N-2*i+1=N-2*t+1+2*(t-i) by omega]
  ring

theorem degree_rank {f : Table} (hm : 2*m ≤ N) (h : InteriorDegree N m t f) :
    qrank (matrix N f) ≤ cost N m (min t (N/2)) := by
  obtain ⟨C,hc,hz⟩ := degree_representation h
  let k := min t (N/2)
  have hk : 2*k ≤ N := by unfold k;omega
  rw [qrank,spectral_formula hc,← sum_range_add_sum_Ico _ (by omega : k+1 ≤ N/2+1)]
  change _ ≤ (N-2*k+1)*N.choose k + 2*volume N k + 4*tailCost N m k
  rw [← mult_low hk,tailCost,Finset.mul_sum]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact Nat.mul_le_mul_left _ (full_block_bound hc.1 (by omega))
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  rw [mul_left_comm 4]
  apply Nat.mul_le_mul_left
  apply corner_bound hc.1 (by omega) hm
  intro a b ha hb
  rw [spectral,Matrix.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  have := mem_Ico.mp hj
  have he := hz j (by unfold k at hl;omega) a b ha hb
  simp [weighted,rational,he]

theorem precision_bound {f : Table} (hs : Signed N f) (hd : Divisible N m f)
    (hm : 2 ≤ m) (hp : (m+1).Prime) (hN : 2*m ≤ N) (t : ℕ) :
    ∃ A : Mat N, Invariant A ∧ Matches (t+1) A (matrix N f) ∧
      qrank A ≤ cost N m (min t (N/2)) :=
  ⟨_,matrix_invariant _ _,approx_matches hs hd hm hp _,degree_rank hN (approx_degree _ _ _ _)⟩

theorem cost_single_layer (hm : 2*m ≤ N) (ht : 2*t ≤ N) :
    cost N m t ≤ 4*volume N m + (N-2*m+1)*N.choose t := by
  unfold cost
  rcases le_total t m with h|h
  · have hh := tail_count hm h
    rw [show N-2*t+1 = N-2*m+1 + 2*(m-t) by omega,add_mul,mul_assoc]
    omega
  rw [tail_zero h,show N-2*m+1=N-2*t+1+2*(t-m) by omega,add_mul _ (2*(t-m)),mul_assoc]
  have hb : volume N t ≤ volume N m + (t-m)*N.choose t := by
    rw [volume,volume,← sum_range_add_sum_Ico _ h]
    apply Nat.add_le_add le_rfl
    calc
      _ ≤ ∑ _i ∈ Ico m t, N.choose t := by
        apply sum_le_sum
        intro i hi
        have hi' := (mem_Ico.mp hi).2.le
        clear h hi
        induction t,hi' using Nat.le_induction with
        | base => exact le_rfl
        | succ t _ ih =>
          exact (ih (by omega)).trans
            (Nat.choose_le_succ_of_lt_half_left (by omega))
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Ico]
  omega

theorem cost_four (hm : 2*m ≤ N) (ht : 1 ≤ m) :
    cost N m 1 + (4*m*N+2) = 4*volume N m + (N+3)*N := by
  have hh := tail_count hm ht
  have he : volume N 1 = 1 := by simp [volume]
  unfold cost
  rw [he,Nat.choose_one_right] at hh
  rw [he,Nat.choose_one_right,show N-2*1+1=N-1 by omega,
    Nat.sub_mul,Nat.one_mul]
  rw [Nat.sub_mul,Nat.one_mul] at hh
  have : N ≤ m*N := by simpa using Nat.mul_le_mul_right N ht
  have : N ≤ N*N := by simpa using Nat.mul_le_mul_right N (by omega : 1 ≤ N)
  rw [mul_assoc,add_mul]
  omega


theorem budgets_together (hm : 2 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    ∃ r s, IsLeast {r | MatrixBudget N m r} r ∧ IsLeast {s | FreeBudget N m s} s ∧
      4*volume N m + (N-2*m-1) + (∑ a ∈ spare N m, layerCost N a) ≤ s ∧
      s ≤ r ∧ r+2 ≤ 4*volume N m + (N-4*m+3)*N ∧
      r ≤ s + 2*N + 2*m - 1 + (if N%2 = 0 then (N-4*m)/2 else 0) := by
  obtain ⟨r,hr⟩ := least_budget N m
  obtain ⟨s,hs⟩ := least_free N m
  have hl : 4*volume N m + (N-2*m-1) + (∑ a ∈ spare N m, layerCost N a) ≤ s := by
    obtain ⟨A,ha,hq⟩ := free_iff.mp hs.1 _ (combined_maximal (by omega) hN)
    exact (combined_lower (by omega) hN ha).trans hq
  have hu : r ≤ cost N m 1 := by
    apply hr.2
    apply (matrix_budget_iff _ _ _).mpr
    intro f hf
    obtain ⟨A,hi,ha,hq⟩ := precision_bound hf.1 hf.2.1 hm hp (by omega) 1
    rw [min_eq_left (by omega)] at hq
    exact ⟨A,hi,ha,hq⟩
  have he := cost_four (by omega : 2*m ≤ N) (by omega)
  rw [show N+3=N-4*m+3+4*m by omega,add_mul] at he
  refine ⟨r,s,hr,hs,hl,hs.2 (free_of_invariant hr.1),by omega,?_⟩
  have hh := spare_sum (by omega) hN
  rw [add_mul (N-4*m),show 3*N = 2*N+N by omega] at he
  omega

theorem example_twenty_six :
    ∃ r, IsLeast {r | MatrixBudget 26 4 r} r ∧ r ≤ 12144 ∧ 12144 < gap 26 4 := by
  obtain ⟨r,_,hr,_,_,_,hu,_⟩ := budgets_together (N := 26) (m := 4) (by decide)
    (by decide) (by decide)
  change r+2 ≤ 12146 at hu
  exact ⟨r,hr,by omega,by decide⟩

end SignMatrixThresholds
