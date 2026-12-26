module

public import SignMatrixThresholds.BinaryKernel

/-! Rank bounds using projections of kernels over the two-element field. -/

@[expose] public section
namespace SignMatrixThresholds.Binary
open Matrix Finset
variable {N h : ℕ} {I J D : Type} [Fintype J] [Fintype D]

private theorem kernel_count (M : Matrix I J K) (c : D → J)
    (h : ∀ x, M *ᵥ x = 0 → (∀ d, x (c d) = 0) → x = 0) :
    Fintype.card J ≤ M.rank + Fintype.card D := by
  let U := LinearMap.ker M.mulVecLin
  let L : U →ₗ[K] D → K :=
    { toFun := fun x d => x.val (c d)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h _ (LinearMap.mem_ker.mp x.property) (congrFun hx))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hl
  have he := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at he
  rw [← he]
  exact Nat.add_le_add le_rfl hl

abbrev Nodes (N : ℕ) := Fin N ⊕ Edge N

def pairMatrix (N : ℕ) : Matrix (Layer N 6) (Edge N) K :=
  of fun X e => if e.val ⊆ X.val then 1 else 0

def evalMatrix (N h : ℕ) (d : K) : Matrix (Layer N h) (Nodes N) K :=
  of fun X => Sum.elim (fun i => (if i ∈ X.val then 1 else 0) - d)
    (fun e => if e.val ⊆ X.val then 1 else 0)

def degreeMatrix (N : ℕ) : Matrix (Fin N ⊕ Unit) (Nodes N) K :=
  of (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun e => if i ∈ e.val then 1 else 0))
    (fun _ _ => 1))

def augmented (N : ℕ) : Matrix (Layer N 3 ⊕ Fin N ⊕ Unit) (Nodes N) K :=
  of (Sum.elim (evalMatrix N 3 1) (degreeMatrix N))

private theorem eval_zero {x : Nodes N → K} {d : K} (hx : evalMatrix N h d *ᵥ x = 0) :
    Vanishes h (fun i => x (.inl i)) (fun e => x (.inr e)) (d * ∑ i, x (.inl i)) := by
  intro X hc
  have he := congrFun hx ⟨X,hc⟩
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,evalMatrix,of_apply,sub_mul,Sum.elim_inl,
    Sum.elim_inr,ite_mul,one_mul,zero_mul,sum_sub_distrib,← Finset.mul_sum,Pi.zero_apply] at he
  rw [← sub_eq_zero,add_sub_right_comm]
  simpa [← sum_filter,edgeSum] using he

private theorem degree_zero {x : Nodes N → K} (hx : degreeMatrix N *ᵥ x = 0) :
    ∀ i, ∑ j, entry (fun e => x (.inr e)) i j = 0 := by
  intro i
  rw [← add_sum_erase _ _ (mem_univ i),sum_star _ (notMem_erase _ _),insert_erase (mem_univ i)]
  have he := congrFun hx (.inl i)
  simpa [mulVec,dotProduct,Fintype.sum_sum_type,degreeMatrix,ite_mul,entry] using he

theorem pair_rank (hN : 8 ≤ N) :
    N.choose 2 ≤ (pairMatrix N).rank := by
  have hx : ∀ x, pairMatrix N *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply even_kernel hN
    intro X hc
    simpa [mulVec,dotProduct,pairMatrix,ite_mul,edgeSum] using congrFun hx ⟨X,hc⟩
  have hl := kernel_count _ (fun e : Empty => e.elim) (fun x h _ => hx x h)
  simpa [Edge] using hl

theorem eval_rank {d : K} (hN : h+2 ≤ N) (hh : h=3 ∨ h=7)
    (hd : d * (N : K) = 0) : N.choose 2 ≤ (evalMatrix N h d).rank := by
  let r : Fin N := ⟨0,by omega⟩
  let s : Fin N := ⟨1,by omega⟩
  let t : Fin N := ⟨2,by omega⟩
  have hst : s ≠ t := by simp [s,t]
  let c : Fin N → Nodes N :=
    fun i => if hi : r ≠ i then .inr (edge r i hi) else .inr (edge s t hst)
  have he : ∀ x, evalMatrix N h d *ᵥ x = 0 → (∀ i, x (c i) = 0) → x = 0 := by
    intro x hx hz
    have hstar (i) : entry (fun e => x (.inr e)) r i = 0 := by
      by_cases hi : r=i
      · simp [entry,hi]
      simpa [entry,c,hi] using hz i
    have hu := eval_zero hx
    have hq := unaugmented_kernel hN hh hu (r := r) hstar (by simp [s,r]) (by simp [t,r])
      hst (by simpa [c] using hz r)
    obtain ⟨P,hp⟩ := odd_const hN hh hu
    have hw := constant_eval (by omega) hu hp (Q := 0) (congrFun hq)
    simp only [hp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,hd,mul_zero,
      zero_mul,add_zero,show (h : K) = 1 by rcases hh with rfl|rfl <;> decide,one_mul] at hw
    funext v
    cases v with
    | inl i => exact (hp i).trans hw
    | inr e => exact congrFun hq e
  have hl := kernel_count _ c he
  simp [Nodes,Edge] at hl
  omega

theorem augmented_rank (hN : 5 ≤ N) (hn : N%2 ≠ 0) :
    N + N.choose 2 ≤ (augmented N).rank := by
  have he : ∀ x, augmented N *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h₁ : evalMatrix N 3 1 *ᵥ x = 0 := funext fun i => congrFun hx (.inl i)
    have h₂ : degreeMatrix N *ᵥ x = 0 := funext fun i => congrFun hx (.inr i)
    have hz := eval_zero h₁
    obtain ⟨Q,hq⟩ := augmented_kernel hN hn hz (degree_zero h₂)
    obtain ⟨P,hp⟩ := odd_const hN (Or.inl rfl) hz
    have hw := constant_eval (by omega) hz hp hq
    have hc : (N : K) = 1 := by
      rw [show N=N/2*2+1 by omega,Nat.cast_add,Nat.cast_mul,
        show ((2 : ℕ) : K) = 0 by decide,mul_zero,zero_add,Nat.cast_one]
    simp only [hp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc,
      show ((3 : ℕ) : K) = 1 by decide,show ((Nat.choose 3 2 : ℕ) : K) = 1 by decide,
      one_mul,add_eq_left] at hw
    have hw' := congrFun h₂ (.inr ())
    simp [mulVec,dotProduct,Fintype.sum_sum_type,degreeMatrix,hp,hq,hw,hc] at hw'
    funext v
    cases v with
    | inl i => exact (hp i).trans hw'
    | inr e => exact (hq e).trans hw
  have hl := kernel_count _ (fun e : Empty => e.elim) (fun x h _ => he x h)
  simpa [Nodes,Edge] using hl

end SignMatrixThresholds.Binary
