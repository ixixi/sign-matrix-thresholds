module

public import SignMatrixThresholds.RankTools
public import SignMatrixThresholds.AllOrders

/-! The action on each harmonic degree, with one matrix indexed by weights. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
noncomputable section

abbrev Weight (N : ℕ) := Fin (N+1)
abbrev Square (N : ℕ) := Matrix (Weight N) (Weight N) ℚ
abbrev Coeff (N : ℕ) := ℕ → Square N

variable {N i j k : ℕ}

def onLayer (N j a : ℕ) : Prop := j ≤ a ∧ a+j ≤ N
instance (N j a : ℕ) : Decidable (onLayer N j a) := by unfold onLayer; infer_instance

def Bounded (C : Coeff N) : Prop :=
  ∀ i a b, C i a b ≠ 0 → onLayer N i a ∧ onLayer N i b

def Represents (A : Matrix (Word N) (Word N) ℚ) (C : Coeff N) : Prop :=
  Bounded C ∧ ∀ (a b : Weight N) (X : Layer N a) (Y : Layer N b),
    A X.val Y.val = ∑ i ∈ range (N/2+1), C i a b * ((X.val ∩ Y.val).card.choose i : ℚ)

def rawBlock (C : Coeff N) (j : ℕ) : Square N :=
  of fun a b => ∑ i ∈ Ico j (N/2+1),
    C i a b * (N-i-j).choose (N-b.val-j) * (a.val-j).choose (i-j)

theorem raw_support {C : Coeff N} (hc : Bounded C) (j : ℕ) (a b : Weight N)
    (h : ¬(onLayer N j a ∧ onLayer N j b)) : rawBlock C j a b = 0 := by
  rw [rawBlock,of_apply]
  apply sum_eq_zero
  intro i hi
  have hz : C i a b = 0 := by
    by_contra h'
    have hm := hc i a b h'
    have := mem_Ico.mp hi
    unfold onLayer at *
    omega
  rw [hz,zero_mul,zero_mul]

private theorem gram_action {H : Type} {F : Matrix (Layer N j) H ℚ}
    (hf : Harmonic F) (hj : j ≤ N/2) (hi : i ≤ N/2)
    (a b : ℕ) (hb : onLayer N j b) :
    (incl N a i * (incl N b i)ᵀ) * (incl N b j * F) =
      if j ≤ i then
        (((N-i-j).choose (N-b-j) : ℚ) * (a-j).choose (i-j)) • (incl N a j * F)
      else 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (incl N b i)ᵀ,
    harmonic_gram hf (by omega) hb.2,Matrix.mul_smul,← Matrix.mul_assoc]
  split
  next h => rw [incl_mul N a h,Matrix.smul_mul,smul_smul]
  next h =>
    have hz : incl N i j = 0 := by
      ext X Y
      have hn : ¬ Y.val ⊆ X.val := fun e => h (by
        simpa only [Y.property,X.property] using card_le_card e)
      simp only [incl,of_apply,ite_eq_right hn,Matrix.zero_apply]
    rw [hz,Matrix.mul_zero,Matrix.zero_mul,smul_zero]

theorem harmonic_action {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N} (hc : Represents A C)
    {H : Type} {F : Matrix (Layer N j) H ℚ} (hf : Harmonic F) (hj : j ≤ N/2)
    (a b : Weight N) (hb : onLayer N j b) :
    A.submatrix (fun X : Layer N a => X.val) (fun Y : Layer N b => Y.val) * (incl N b j * F) =
      rawBlock C j a b • (incl N a j * F) := by
  have he : A.submatrix (fun X : Layer N a => X.val) (fun Y : Layer N b => Y.val) =
      ∑ i ∈ range (N/2+1), C i a b • (incl N a i * (incl N b i)ᵀ) := by
    ext X Y
    simp only [submatrix_apply,hc.2,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,incl_common]
  rw [he,Matrix.sum_mul,rawBlock,of_apply,Finset.sum_smul,
    ← sum_subset (show Ico j (N/2+1) ⊆ range (N/2+1) from
      fun i hi => mem_range.mpr (mem_Ico.mp hi).2)]
  · apply sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rw [Matrix.smul_mul,gram_action hf hj (by omega) a b hb,ite_eq_left h₁,smul_smul,mul_assoc]
  intro i hi hi'
  simp only [mem_range,mem_Ico] at hi hi'
  rw [Matrix.smul_mul,gram_action hf hj (by omega) a b hb,
    ite_eq_right (by omega : ¬ j ≤ i),smul_zero]

private def extend {a : ℕ} (f : Layer N a → ℚ) : Word N → ℚ :=
  fun X => if h : X.card = a then f ⟨X,h⟩ else 0

private theorem extend_sum {a : ℕ} (f : Layer N a → ℚ) (g : Word N → ℚ) :
    ∑ X, g X * extend f X = ∑ X : Layer N a, g X.val * f X := by
  let b (X : Word N) := g X * extend f X
  have he : ∑ X, b X = ∑ X : Layer N a, b X.val := by
    rw [← sum_subtype (univ.filter fun X : Word N => X.card = a)
      (p := fun X => X.card = a) (by simp) b]
    exact (sum_subset (filter_subset _ _) (fun X _ hx => by
      simp only [mem_filter,mem_univ,true_and] at hx
      simp [b,extend,hx])).symm
  exact he.trans (sum_congr rfl fun X _ => by simp [b,extend,X.property])

private theorem extend_compress {a b : ℕ} (l : Layer N a → ℚ)
    (r : Layer N b → ℚ) (A : Matrix (Word N) (Word N) ℚ) :
    ∑ Z, (∑ X, extend l X * A X Z) * extend r Z =
    ∑ Z : Layer N b, (∑ X : Layer N a, l X * A X.val Z.val) * r Z := by
  rw [extend_sum]
  apply sum_congr rfl
  intro Z _
  congr 1
  simpa only [mul_comm] using extend_sum l (fun X => A X Z.val)


private abbrev Channel (N : ℕ) := Σ j : Fin (N/2+1), Fin (mult N j)
private abbrev Slot (N : ℕ) := Σ _ : Channel N, Weight N

private def Acts (A : Matrix (Word N) (Word N) ℚ) (D : Coeff N) : Prop :=
  Bounded D ∧ ∀ {j : ℕ} {H : Type} {F : Matrix (Layer N j) H ℚ}, Harmonic F →
    j ≤ N/2 → ∀ (a b : Weight N), onLayer N j b →
    A.submatrix (fun X : Layer N a => X.val) (fun Y : Layer N b => Y.val) * (incl N b j * F) =
      D j a b • (incl N a j * F)

private def diagMask (N j : ℕ) : Square N :=
  diagonal (fun a => if onLayer N j a then 1 else 0)

private theorem acts_one (N : ℕ) : Acts (1 : Matrix (Word N) (Word N) ℚ) (diagMask N) := by
  constructor
  · intro j a b h
    by_cases he : a = b
    · subst b
      simpa [diagMask] using h
    simp [diagMask,he] at h
  intro j H F _ _ a b hb
  by_cases h : a = b
  · subst a
    have he : (1 : Matrix (Word N) (Word N) ℚ).submatrix
        (fun X : Layer N b => X.val) (fun Y : Layer N b => Y.val) = 1 := by
      ext X Y
      simp [one_apply,Subtype.val_inj]
    rw [he,Matrix.one_mul,diagMask,diagonal_apply_eq,ite_eq_left hb,one_smul]
  have hz : (1 : Matrix (Word N) (Word N) ℚ).submatrix
      (fun X : Layer N a => X.val) (fun Y : Layer N b => Y.val) = 0 := by
    ext X Y
    have he : X.val ≠ Y.val := fun e => h (Fin.ext (X.property.symm.trans
      ((congrArg card e).trans Y.property)))
    simp only [submatrix_apply,one_apply_ne he,Matrix.zero_apply]
  rw [hz,Matrix.zero_mul,diagMask,diagonal_apply_ne _ h,zero_smul]

private theorem coordinate_maps (N : ℕ) :
    ∃ (L : Matrix (Slot N) (Word N) ℚ) (R : Matrix (Word N) (Slot N) ℚ),
      ∀ A D, Acts A D → L*A*R = blockDiagonal' (fun i : Channel N => D i.1.val) := by
  choose F hf hr using fun j => harmonic_vectors N j
  have aux (j a : ℕ) : ∃ P : Matrix (Fin (mult N j)) (Fin (mult N j)) ℚ,
      onLayer N j a → P * ((incl N a j * F j)ᵀ * (incl N a j * F j)) = 1 := by
    by_cases h : onLayer N j a
    · obtain ⟨P,hP⟩ := harmonic_dual (hf j) (hr j) h.1 h.2
      exact ⟨P,fun _ => hP⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose P hP using aux
  let U (j a : ℕ) := incl N a j * F j
  let V (j a : ℕ) := P j a * (U j a)ᵀ
  let L : Matrix (Slot N) (Word N) ℚ := of fun i X =>
    if onLayer N i.1.1 i.2 then extend ((V i.1.1 i.2).row i.1.2) X else 0
  let R : Matrix (Word N) (Slot N) ℚ := of fun X i =>
    if onLayer N i.1.1 i.2 then extend ((U i.1.1 i.2).col i.1.2) X else 0
  refine ⟨L,R,?_⟩
  intro A D hd
  ext ⟨⟨j,r⟩,a⟩ ⟨⟨k,s⟩,b⟩
  by_cases h : onLayer N j a ∧ onLayer N k b
  · obtain ⟨ha,hb⟩ := h
    have e : (L*A*R) ⟨⟨j,r⟩,a⟩ ⟨⟨k,s⟩,b⟩ =
        (V j a * A.submatrix (fun X : Layer N a => X.val) (fun Y : Layer N b => Y.val) *
        U k b) r s := by
      simp only [mul_apply,L,R,of_apply,ite_eq_left ha,ite_eq_left hb]
      exact extend_compress _ _ _
    rw [e,Matrix.mul_assoc,show U k b = _ from rfl,
      hd.2 (hf _) (by omega : k.val ≤ N/2) a b hb,Matrix.mul_smul]
    unfold V U
    rw [Matrix.mul_assoc]
    by_cases hj : j = k
    · subst k
      rw [hP _ _ ha,Matrix.smul_apply,smul_eq_mul,one_apply]
      by_cases he : r = s
      · subst s
        rw [blockDiagonal'_apply_eq,ite_eq_left (rfl : r = r),mul_one]
      have hn : (⟨j,r⟩ : Channel N) ≠ ⟨j,s⟩ := by simpa
      rw [blockDiagonal'_apply_ne _ _ _ hn,ite_eq_right he,mul_zero]
    have hn : (⟨j,r⟩ : Channel N) ≠ ⟨k,s⟩ := fun h => hj (congrArg Sigma.fst h)
    by_cases he : D k.val a b = 0
    · rw [he,zero_smul,Matrix.zero_apply,blockDiagonal'_apply_ne _ _ _ hn]
    have hk := (hd.1 _ _ _ he).1
    rw [harmonic_orth (hf j) (hf k) ha.1 hk.1 ha.2 hk.2
      (fun e => hj (Fin.ext e)),Matrix.mul_zero,smul_zero,Matrix.zero_apply,
      blockDiagonal'_apply_ne _ _ _ hn]
  have hz : (L*A*R) ⟨⟨j,r⟩,a⟩ ⟨⟨k,s⟩,b⟩ = 0 := by
    by_cases ha : onLayer N j a
    · have hb : ¬onLayer N k b := fun e => h ⟨ha,e⟩
      simp [mul_apply,R,hb]
    simp [mul_apply,L,ha]
  rw [hz]
  by_cases he : (⟨j,r⟩ : Channel N) = ⟨k,s⟩
  · cases he
    rw [blockDiagonal'_apply_eq]
    exact (of_not_not fun h' => h (hd.1 _ _ _ h')).symm
  rw [blockDiagonal'_apply_ne _ _ _ he]


private theorem channels_rank (D : Coeff N) :
    (blockDiagonal' (fun i : Channel N => D i.1.val)).rank =
      ∑ j ∈ range (N/2+1), mult N j * (D j).rank := by
  rw [rank_blocks,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun j => mult N j * (D j).rank) _

theorem mult_sum (h : 2*k ≤ N) :
    ∑ j ∈ range (k+1), mult N j = N.choose k := by
  induction k with
  | zero => simp [mult]
  | succ k ih =>
    rw [sum_range_succ,ih (by omega),add_comm]
    simpa [mult] using gap_add_previous (m := k+1) (by omega) h

private theorem mask_sum (N : ℕ) :
    ∑ j ∈ range (N/2+1), mult N j * (diagMask N j).rank = Fintype.card (Word N) := by
  have he (j : ℕ) : mult N j * (diagMask N j).rank =
      ∑ a : Weight N, if onLayer N j a then mult N j else 0 := by
    rw [diagMask,rank_diagonal,Fintype.card_subtype,← sum_filter,sum_const,smul_eq_mul,mul_comm]
    simp
  simp_rw [he]
  rw [sum_comm]
  have ha (a : Weight N) : ∑ j ∈ range (N/2+1), (if onLayer N j a then mult N j else 0) =
      N.choose a.val := by
    rw [← sum_filter,show (range (N/2+1)).filter (fun j => onLayer N j a) =
        range (min a.val (N-a.val)+1) by apply Finset.ext;intro j; rw [mem_filter,mem_range,mem_range]; unfold onLayer;omega,
      mult_sum (by omega)]
    rcases le_total a.val (N-a.val) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,Nat.choose_symm (by omega)]
  simp_rw [ha]
  rw [Fin.sum_univ_eq_sum_range (fun a => N.choose a),Nat.sum_range_choose]
  simp [Word]

theorem harmonic_rank {A : Matrix (Word N) (Word N) ℚ} {C : Coeff N} (hc : Represents A C) :
    A.rank = ∑ j ∈ range (N/2+1), mult N j * (rawBlock C j).rank := by
  obtain ⟨L,R,h⟩ := coordinate_maps N
  have h₁ := congrArg rank (h 1 _ (acts_one N))
  rw [Matrix.mul_one,channels_rank,mask_sum] at h₁
  have h₂ : Acts A (rawBlock C) :=
    ⟨fun j a b h => of_not_not fun hh => h (raw_support hc.1 j a b hh),
      fun hf => harmonic_action hc hf⟩
  rw [← channels_rank,← h A _ h₂]
  refine le_antisymm ?_ ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have hl := rank_mul_le_left L R
  have hr := rank_mul_le_right L R
  have h₃ := rank_mul_ge L A
  have h₄ := rank_mul_ge (L*A) R
  omega

end
end SignMatrixThresholds
