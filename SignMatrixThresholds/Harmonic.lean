module

public import SignMatrixThresholds.Layers
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! Inclusion maps on the Boolean lattice and the harmonic subspaces. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset

variable {N a b i j k : ℕ}

def incl (N a j : ℕ) : Matrix (Layer N a) (Layer N j) ℚ :=
  of fun X Z => if Z.val ⊆ X.val then 1 else 0

theorem layer_card (N j : ℕ) : Fintype.card (Layer N j) = N.choose j := by
  unfold Layer
  rw [Fintype.card_subtype]
  have he : (univ.filter fun X : Word N => X.card = j) = powersetCard j univ := by
    ext X
    simp [mem_powersetCard]
  rw [he,card_powersetCard,card_univ,Fintype.card_fin]

theorem card_between {X Z : Word N} (h : Z ⊆ X) (hj : Z.card ≤ j) :
    (univ.filter fun Y : Layer N j => Y.val ⊆ X ∧ Z ⊆ Y.val).card =
    (X.card-Z.card).choose (j-Z.card) := by
  rw [← card_sdiff_of_subset h, ← card_powersetCard]
  apply card_bij (fun Y _ => Y.val \ Z)
  · intro Y hy
    obtain ⟨hy,hz⟩ := (mem_filter.mp hy).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hy (Subset.refl _),
      by rw [card_sdiff_of_subset hz,Y.property]⟩
  · intro U hu V hv he
    have h₁ := (mem_filter.mp hu).2.2
    have h₂ := (mem_filter.mp hv).2.2
    exact Subtype.ext (by rw [← sdiff_union_of_subset h₁,he,sdiff_union_of_subset h₂])
  intro T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hd : Disjoint T Z := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hs hx)).2
  have ht' : T ⊆ X := hs.trans sdiff_subset
  refine ⟨⟨T ∪ Z,by rw [card_union_of_disjoint hd,hc]; omega⟩,
    mem_filter.mpr ⟨mem_univ _,union_subset ht' h,subset_union_right⟩, ?_⟩
  change (T ∪ Z) \ Z = T
  rw [union_sdiff_right,sdiff_eq_self_of_disjoint hd]

theorem incl_self (N a : ℕ) : incl N a a = 1 := by
  ext X Y
  have he : Y.val ⊆ X.val ↔ X = Y := by
    constructor
    · exact fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [X.property,Y.property])).symm
    rintro rfl
    exact Subset.refl _
  simp only [incl,of_apply,he,one_apply]

theorem incl_mul (N a : ℕ) (hij : j ≤ i) :
    incl N a i * incl N i j = ((a-j).choose (i-j) : ℚ) • incl N a j := by
  ext X Z
  rw [mul_apply]
  simp only [incl, of_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    ← ite_and, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases hx : Z.val ⊆ X.val
  · rw [card_between hx (by rw [Z.property]; exact hij),X.property,Z.property,ite_eq_left hx,mul_one]
  rw [ite_eq_right hx,mul_zero]
  simp [filter_eq_empty_iff.mpr (show ∀ Y ∈ (univ : Finset (Layer N i)),
    ¬(Y.val ⊆ X.val ∧ Z.val ⊆ Y.val) from fun _ _ h => hx (h.2.trans h.1))]

theorem incl_common (i : ℕ) (X : Layer N a) (Z : Layer N b) :
    (incl N a i * (incl N b i)ᵀ) X Z = ((X.val ∩ Z.val).card.choose i : ℚ) := by
  rw [mul_apply]
  simp only [incl,transpose_apply,of_apply,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  simpa [subset_inter_iff] using congrArg (Nat.cast : ℕ → ℚ)
    (card_between (j := i) (X := X.val ∩ Z.val) (empty_subset _) (by simp))

private theorem common_super (ha : a ≤ N) (X : Layer N i) (Z : Layer N j) :
    ((incl N a i)ᵀ * incl N a j) X Z =
    ((N-(X.val ∪ Z.val).card).choose (N-a) : ℚ) := by
  rw [mul_apply]
  simp only [incl,transpose_apply,of_apply,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  congr 1
  rw [← show (X.val ∪ Z.val)ᶜ.card = N-(X.val ∪ Z.val).card by rw [card_compl,Fintype.card_fin],
    ← card_powersetCard]
  apply card_bij (fun Y _ => Y.valᶜ)
  · intro Y hy
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy).2
    exact mem_powersetCard.mpr ⟨compl_le_compl (union_subset h₁ h₂),by simp [card_compl,Y.property]⟩
  · exact fun _ _ _ _ he => Subtype.ext (compl_injective he)
  intro T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hu : X.val ∪ Z.val ⊆ Tᶜ := by simpa using compl_le_compl hs
  refine ⟨⟨Tᶜ,by simp [card_compl,hc];omega⟩,
    mem_filter.mpr ⟨mem_univ _, subset_union_left.trans hu,subset_union_right.trans hu⟩,compl_compl T⟩


theorem incl_gram (hij : i+j ≤ N) (ha : a ≤ N) :
    (incl N a i)ᵀ * incl N a j =
    ∑ k ∈ range (N-a+1), ((N-i-j).choose (N-a-k) : ℚ) •
        (incl N i k * (incl N j k)ᵀ) := by
  ext X Z
  rw [common_super ha,show N-(X.val ∪ Z.val).card = (X.val ∩ Z.val).card+(N-i-j) by
    have h := card_union_add_card_inter X.val Z.val
    rw [X.property,Z.property] at h
    omega,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_sum,Nat.cast_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,incl_common]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Each column is killed by the down operator. -/
def Harmonic {H : Type} (F : Matrix (Layer N j) H ℚ) : Prop :=
  0 < j → (incl N j (j-1))ᵀ * F = 0

variable {H : Type}

theorem harmonic_vanish {F : Matrix (Layer N j) H ℚ} (hf : Harmonic F) (hij : i < j) :
    (incl N j i)ᵀ * F = 0 := by
  have h := congrArg (fun M => Mᵀ * F) (incl_mul N j (show i ≤ j-1 by omega))
  simp only [transpose_mul,Matrix.mul_assoc,hf (by omega),Matrix.mul_zero,transpose_smul,
    Matrix.smul_mul] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (by exact_mod_cast (Nat.choose_pos (by omega : j-1-i ≤ j-i)).ne')

theorem harmonic_gram {F : Matrix (Layer N j) H ℚ} (hf : Harmonic F)
    (hij : i+j ≤ N) (ha : a+j ≤ N) :
    (incl N a i)ᵀ * incl N a j * F =
    ((N-i-j).choose (N-a-j) : ℚ) • (incl N i j * F) := by
  rw [incl_gram hij (by omega),Matrix.sum_mul,
    sum_eq_single_of_mem j (mem_range.mpr (by omega : j < N-a+1)),incl_self,
    transpose_one,Matrix.mul_one,Matrix.smul_mul]
  intro k _ hk
  rw [Matrix.smul_mul,Matrix.mul_assoc]
  rcases lt_or_gt_of_ne hk with h|h
  · rw [harmonic_vanish hf h,Matrix.mul_zero,smul_zero]
  have hzero : incl N j k = 0 := by
    ext X Y
    have hn : ¬Y.val ⊆ X.val := fun e => h.not_ge (by
      simpa only [Y.property,X.property] using card_le_card e)
    simp only [incl,of_apply,ite_eq_right hn,Matrix.zero_apply]
  rw [hzero,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,smul_zero]


def mult (N j : ℕ) := if j = 0 then 1 else gap N j

theorem harmonic_vectors (N j : ℕ) :
    ∃ F : Matrix (Layer N j) (Fin (mult N j)) ℚ, Harmonic F ∧
      F.rank = Fintype.card (Fin (mult N j)) := by
  let D := if j = 0 then (0 : Matrix (Layer N (j-1)) (Layer N j) ℚ)
    else (incl N j (j-1))ᵀ
  let K := LinearMap.ker D.mulVecLin
  have hk : mult N j ≤ Module.finrank ℚ K := by
    have h : D.rank + Module.finrank ℚ K = N.choose j := by
      have he := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
      rw [Module.finrank_pi,layer_card] at he
      exact he
    by_cases hj : j = 0
    · simp [hj,D] at h
      simpa [mult,hj] using h.ge
    have hh := D.rank_le_card_height
    rw [layer_card] at hh
    simp only [mult,hj,ite_false,gap]
    omega
  let e := Fin.castLEEmb hk
  let B := Module.finBasis ℚ K
  let F : Matrix (Layer N j) (Fin (mult N j)) ℚ := of fun X t => (B (e t)).val X
  have hi : LinearIndependent ℚ Fᵀ.row :=
    (B.linearIndependent.comp e e.injective).map' K.subtype
      (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  refine ⟨F,?_,by rw [← rank_transpose];exact hi.rank_matrix⟩
  intro hj
  have hd : (incl N j (j-1))ᵀ = D := by simp [D,hj.ne']
  rw [hd]
  ext i t
  exact congrFun (LinearMap.mem_ker.mp (B (e t)).property) i

theorem harmonic_orth {H' : Type} {F : Matrix (Layer N j) H ℚ}
    {G : Matrix (Layer N k) H' ℚ} (hf : Harmonic F) (hg : Harmonic G)
    (hj : j ≤ a) (hk : k ≤ a) (ha : a+j ≤ N) (hb : a+k ≤ N) (hne : j ≠ k) :
    (incl N a j * F)ᵀ * (incl N a k * G) = 0 := by
  have aux {i l : ℕ} {I J : Type} {U : Matrix (Layer N i) I ℚ}
      {V : Matrix (Layer N l) J ℚ} (hv : Harmonic V) (hi : i ≤ a) (hl : a+l ≤ N)
      (h : i < l) : (incl N a i * U)ᵀ * (incl N a l * V) = 0 := by
    have hz : incl N i l = 0 := by
      ext X Y
      have hn : ¬Y.val ⊆ X.val := fun e => h.not_ge (by
        simpa only [Y.property,X.property] using card_le_card e)
      simp only [incl,of_apply,ite_eq_right hn,Matrix.zero_apply]
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (incl N a i)ᵀ,
      harmonic_gram hv (by omega) hl,hz,Matrix.zero_mul,smul_zero,Matrix.mul_zero]
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux hg hj hb h
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using
    congrArg Matrix.transpose (aux (U := G) hf hk ha h)

theorem harmonic_dual [Fintype H] [DecidableEq H] {F : Matrix (Layer N j) H ℚ}
    (hf : Harmonic F) (hr : F.rank = Fintype.card H)
    (hj : j ≤ a) (ha : a+j ≤ N) :
    ∃ R : Matrix H H ℚ, R * ((incl N a j * F)ᵀ * (incl N a j * F)) = 1 := by
  have hu : (incl N a j * F)ᵀ * (incl N a j * F) =
      ((N-j-j).choose (N-a-j) : ℚ) • (Fᵀ * F) := by
    rw [transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (incl N a j)ᵀ,
      harmonic_gram hf (by omega) ha,incl_self, Matrix.one_mul, Matrix.mul_smul]
  have hc : ((N-j-j).choose (N-a-j) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : N-a-j ≤ N-j-j)).ne'
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr
      (show (Fᵀ * F).rank = Fintype.card H by rw [rank_transpose_mul_self,hr]))
  refine ⟨((N-j-j).choose (N-a-j) : ℚ)⁻¹ • Rᵀ,?_⟩
  have he := congrArg Matrix.transpose hR
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_one] at he
  rw [hu,Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ hc,he]

end SignMatrixThresholds
