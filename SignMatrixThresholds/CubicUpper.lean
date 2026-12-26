module

public import SignMatrixThresholds.CubicWindows

/-! Quadratic residues on the third order boundary. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N m : ℕ}

theorem spectral_obstruction {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N}
    (hc : Represents A C) (hm : 0 < m) (hN : 2*m ≤ N) (h : A.rank < gap N m) :
    spectral C m = 0 := by
  by_contra hn
  have hl := single_le_sum (f := fun i => mult N i * (spectral C i).rank)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : m < N/2+1))
  rw [spectral_formula hc] at h
  have h' : gap N m ≤ mult N m * (spectral C m).rank := by
    rw [mult,ite_eq_right hm.ne']
    exact Nat.le_mul_of_pos_right _ (high_pos hn)
  exact h.not_ge (h'.trans hl)

theorem cubic_lift (hN : 8 ≤ N) {f : Table} (hs : Signed N f) (hd : Divisible N 3 f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧
      qrank A ≤ (N-1)*N+2 + gap N 2 * 8 := by
  choose x y z hz hy hw he using fun a b : Weight N =>
    cubic_data (hs a (by omega) b (by omega)) (hd a (by omega) b (by omega)) (base N a b)
  let A : Mat N := of fun X Z =>
    x (wt X) (wt Z) + y (wt X) (wt Z) * (X ∩ Z).card + z (wt X) (wt Z) * (X ∩ Z).card.choose 2
  let C : Coeff N := fun i => of fun a b =>
    if i = 0 then ↑(x a b) else if i = 1 then ↑(y a b) else if i = 2 then ↑(z a b) else 0
  have hcz (i : ℕ) (hi : 2 < i) (a b : Weight N) : C i a b = 0 := by
    simp [C,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  refine ⟨A,?_,?_,?_⟩
  · intro e X Z
    have h (Y : Word N) : wt (Y.map e.toEmbedding) = wt Y := Fin.ext (card_map _)
    simp [A,h,← map_inter]
  · intro X Z
    obtain ⟨hl,hu⟩ := intersection_bounds X Z
    have hh := he (wt X) (wt Z) ((X ∩ Z).card - base N X.card Z.card)
      (by simp only [wt,width];omega)
    simp only [line,wt,Nat.add_sub_of_le hl] at hh
    exact hh
  have hc : Represents (A.map Int.cast) C := by
    constructor
    · intro i a b hi
      have hl : i ≤ width N a b := by
        by_contra! hf
        by_cases hh : 2 < i
        · exact hi (hcz i hh a b)
        rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
        · simp [C,hy a b hf] at hi
        simp [C,hz a b hf] at hi
      unfold width base at hl
      unfold onLayer;omega
    intro a b X Z
    rw [← sum_subset (range_mono (by omega : 3 ≤ N/2+1)) (by
      intro i _ hi
      rw [mem_range] at hi
      rw [hcz _ (by omega),zero_mul])]
    have hx : wt X.val = a := Fin.ext X.property
    have hy' : wt Z.val = b := Fin.ext Z.property
    simp [A,hx,hy',sum_range_succ,C]
  have ht : (spectral C 2).rank ≤ 8 := by
    apply corner_bound (m := 4) hc.1 (by omega) (by omega)
    intro a b ha hb
    rw [spectral,Matrix.sum_apply]
    refine sum_eq_zero fun i hi => ?_
    by_cases h : 2 < i
    · simp [weighted,hcz i h]
    have := mem_Ico.mp hi
    have h' : 4 ≤ width N a b := by unfold onLayer at *;unfold width base;omega
    simp [weighted,C,show i=2 by omega,hw a b h']
  have h₀ : (spectral C 0).rank ≤ N+1 := full_block_bound hc.1 (by omega)
  have h₁ : (spectral C 1).rank ≤ N-1 := by
    have := full_block_bound (i := 1) hc.1 (by omega)
    omega
  rw [qrank,rank_split hc (by omega),sum_eq_single_of_mem 2 (mem_Ico.mpr ⟨le_rfl,by omega⟩)]
  · have hf : N+1 + (N-1)*(N-1) = (N-1)*N+2 := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [hn,Nat.succ_sub_one,Nat.succ_eq_add_one];ring
    rw [← hf]
    exact Nat.add_le_add (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)) (Nat.mul_le_mul_left _ ht)
  intro i hi hn
  have := mem_Ico.mp hi
  have hu : spectral C i = 0 := by
    ext a b
    rw [spectral,Matrix.sum_apply,Matrix.zero_apply]
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ico.mp hj
    simp [weighted,hcz j (by omega)]
  rw [hu,rank_zero,mul_zero]
end SignMatrixThresholds
