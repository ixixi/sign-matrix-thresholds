module

public import SignMatrixThresholds.Upper

/-! Rational factorizations of integral approximants affine in the overlap. -/

@[expose] public section

namespace SignMatrixThresholds
open Matrix Finset
variable {N m : ℕ}

theorem trunc_two (s : ℤ) (u : ℕ) : trunc s 2 u = 1 + (s-1)*u := by
  cases u with
  | zero => simp [trunc]
  | succ k =>
    unfold trunc
    rw [← sum_subset (range_mono (show 2 ≤ k+1+1 by omega))]
    · simp [sum_range_succ,mul_comm]
    intro i _ hi
    simp [show ¬ i ≤ 1 by simp at hi; omega]

theorem affine_rank (hm : 0 < m) (hN : 2*m ≤ N) (p q : ℕ → ℕ → ℤ) :
    qrank (matrix N (fun a b u =>
      if a ∈ Icc m (N-m) then p a b + q a b * u else 0)) ≤ (N-2*m+1)*N := by
  let F := Icc m (N-m) ×ˢ (univ : Finset (Fin N))
  let L : Matrix (Word N) F ℚ := of fun X t =>
    if t.val.1 = X.card ∧ t.val.2 ∈ X then 1 else 0
  let R : Matrix F (Word N) ℚ := of fun t Y =>
    (p t.val.1 Y.card : ℚ) / t.val.1 + if t.val.2 ∈ Y then (q t.val.1 Y.card : ℚ) else 0
  rw [qrank]
  suffices h : (matrix N (fun a b u => if a ∈ Icc m (N-m) then p a b + q a b * u else 0)).map (Int.cast : ℤ → ℚ) = L * R from by
    rw [h]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    rw [Fintype.card_coe,show F = _ from rfl,card_product,card_univ,Fintype.card_fin,Nat.card_Icc]
    exact le_of_eq (by congr 1; omega)
  ext X Y
  rw [map_apply, mul_apply]
  simp only [matrix, of_apply, L, R]
  rw [sum_coe_sort F (fun t : ℕ × Fin N => (if t.1 = X.card ∧ t.2 ∈ X then (1:ℚ) else 0) *
    ((p t.1 Y.card : ℚ)/t.1 + if t.2 ∈ Y then (q t.1 Y.card : ℚ) else 0)), sum_product]
  by_cases hx : X.card ∈ Icc m (N-m)
  · rw [ite_eq_left hx,sum_eq_single_of_mem X.card hx]
    · simp only [true_and,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_add_distrib,sum_const,nsmul_eq_mul,Int.cast_add,Int.cast_mul,
        Int.cast_natCast]
      have hpos : (X.card : ℚ) ≠ 0 := by exact_mod_cast (hm.trans_le (mem_Icc.mp hx).1).ne'
      rw [mul_div_cancel₀ _ hpos,mul_comm]
    intro a _ ha
    simp [ha]
  rw [ite_eq_right hx,Int.cast_zero]
  exact (sum_eq_zero fun a ha => by simp [show a ≠ X.card by rintro rfl; contradiction]).symm

theorem affine_bound (hm : 0 < m) (hN : 2*m ≤ N) (f : Table) :
    qrank (matrix N (approx N m 2 f)) ≤ 4*volume N m + (N-2*m+1)*N := by
  let p (a b : ℕ) := if b ∈ Icc m (N-m) then phase N f a b else 0
  let q (a b : ℕ) := p a b * (mode N f a b - 1)
  apply (approx_rank_from_core m 2 f).trans
  apply Nat.add_le_add le_rfl
  have he : core N m 2 f = fun a b (u : ℕ) =>
      if a ∈ Icc m (N-m) then p a b + q a b * u else 0 := by
    funext a b u
    by_cases ha : a ∈ Icc m (N-m) <;> by_cases hb : b ∈ Icc m (N-m) <;>
      simp [-mem_Icc,core,ha,hb,p,q,trunc_two]
    ring
  rw [he]
  exact affine_rank hm hN p q

theorem two_pattern {f : Table} (hs : Signed N f) (hd : Divisible N 2 f)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ∃ c s : ℤ, Sign s ∧ ∀ u, base N a b ≤ u → u ≤ min a b → f a b u = c * s^u := by
  by_cases hw : 2 ≤ width N a b
  · exact ⟨_,_,interior_formula hs hd le_rfl (by decide) ha hb hw⟩
  by_cases hw' : 1 ≤ width N a b
  · have hx := hs _ ha _ hb 0 (by omega)
    have hy := hs _ ha _ hb 1 hw'
    have ht : Sign (mode N f a b) := hx.mul hy
    refine ⟨phase N f a b,mode N f a b,ht,?_⟩
    intro u hu hv
    unfold width at hw
    have he : f a b u = line N f a b 0 * mode N f a b ^ (u-base N a b) := by
      rcases (show u = base N a b ∨ u = base N a b+1 by omega) with rfl|rfl
      · simp [line]
      · rw [Nat.add_sub_cancel_left,pow_one,mode]
        change line N f a b 1 = _
        rcases hx with e|e <;> rw [e] <;> ring
    rw [he,phase,show mode N f a b ^ u =
      mode N f a b ^ base N a b * mode N f a b ^ (u-base N a b) by
        rw [← pow_add,Nat.add_sub_of_le hu]]
    rcases ht.pow (base N a b) with e|e <;> rw [e] <;> ring
  refine ⟨f a b (base N a b),1,Or.inl rfl,?_⟩
  intro u hu hv
  unfold width at hw'
  simp [show u = base N a b by omega]

theorem second_order_upper (hN : 2 ≤ N) {f : Table} (hs : Signed N f) (hd : Divisible N 2 f) :
    ∃ A : Mat N, Invariant A ∧ Matches 2 A (matrix N f) ∧ qrank A ≤ (N-1)*N + 2 := by
  have h (a b : ℕ) : ∃ c s : ℤ, Sign s ∧ (a ≤ N → b ≤ N →
      ∀ u, base N a b ≤ u → u ≤ min a b → f a b u = c*s^u) := by
    by_cases ha : a ≤ N ∧ b ≤ N
    · obtain ⟨c,s,ht,he⟩ := two_pattern hs hd ha.1 ha.2
      exact ⟨c,s,ht,fun _ _ => he⟩
    exact ⟨1,1,Or.inl rfl,fun h₁ h₂ => False.elim (ha ⟨h₁,h₂⟩)⟩
  choose c s ht he using h
  let q (a b : ℕ) := c a b * (s a b - 1)
  let g : Table := fun a b u => c a b + q a b * u
  refine ⟨matrix N g,matrix_invariant _ _,?_,?_⟩
  · intro X Y
    obtain ⟨hl,hu⟩ := intersection_bounds X Y
    simp only [matrix,of_apply,he _ _ (weight_le X) (weight_le Y) _ hl hu]
    have hh := dvd_mul_of_dvd_left (truncation (ht X.card Y.card) 2 (X ∩ Y)) (c X.card Y.card)
    rw [trunc_two] at hh
    convert hh using 1
    unfold g q
    ring
  let F := Icc 1 (N-1)
  let B := (matrix N (fun a b u => if a ∈ F then g a b u else 0)).map (Int.cast : ℤ → ℚ)
  let C : Matrix (Word N) (Word N) ℚ := of fun X Y =>
    if X.card ∈ F then 0 else (matrix N g X Y : ℚ)
  have eq : (matrix N g).map (Int.cast : ℤ → ℚ) = B + C := by
    ext X Y
    by_cases hX : X.card ∈ F <;> simp [B,C,matrix,hX]
  have hb : B.rank ≤ (N-1)*N := by
    rw [show N-1 = N-2*1+1 by omega]
    exact affine_rank (m := 1) (by decide) hN c q
  have hc : C.rank ≤ 2 := by
    apply (rank_le_card_of_support_subset C {∅,univ} ?_).trans
    · exact (card_insert_le _ _).trans (by simp)
    rw [Function.support_subset_iff']
    intro X hx
    have hX : X.card ∈ F := by
      have h₀ : X ≠ ∅ := fun t => hx (mem_insert.mpr (Or.inl t))
      have h₁ : X ≠ univ := fun t => hx (mem_insert.mpr (Or.inr (mem_singleton.mpr t)))
      have hl := card_pos.mpr (nonempty_iff_ne_empty.mpr h₀)
      have hu := card_lt_card (show X ⊂ univ from ⟨subset_univ _,fun t =>
        h₁ (Subset.antisymm (subset_univ _) t)⟩)
      simp only [card_univ,Fintype.card_fin] at hu
      exact mem_Icc.mpr ⟨hl,by omega⟩
    funext Y
    simp [C,hX]
  rw [qrank,eq]
  exact (rank_add_le B C).trans (Nat.add_le_add hb hc)

end SignMatrixThresholds
