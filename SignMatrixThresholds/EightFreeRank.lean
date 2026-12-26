module

public import SignMatrixThresholds.EightFreeSupport

/-! A rank bound using differences along the three involutions. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Matrix Finset Binary Module

private abbrev Outside := {X : Word 8 // X ≠ ∅ ∧ X.card ≠ 4}

private theorem outside_card : Fintype.card Outside = 185 := by
  unfold Outside
  rw [Fintype.card_subtype]
  have he : (univ.filter fun X : Word 8 => X ≠ ∅ ∧ X.card ≠ 4) =
      (insert ∅ (powersetCard 4 (univ : Word 8)))ᶜ := by
    ext X
    simp [mem_powersetCard]
  rw [he,card_compl,card_insert_of_notMem (by simp [mem_powersetCard]),card_powersetCard,
    card_univ,Fintype.card_fin,Fintype.card_finset,Fintype.card_fin]
  decide

private def move (i : Fin 3) (X : Word 8) := X.map (tau i).toEmbedding

private theorem move_twice (i : Fin 3) (X : Word 8) : move i (move i X) = X := by
  unfold move
  rw [Finset.map_map,show (tau i).toEmbedding.trans (tau i).toEmbedding =
    Function.Embedding.refl _ from Function.Embedding.ext (tau_self i),Finset.map_refl]

private def outsideMove (i : Fin 3) (X : Outside) : Outside :=
  ⟨move i X.val,by simpa [move] using X.property⟩

private def delta {I : Type} [DecidableEq I] (p : Fin 3 → I → I) :
    Matrix (Fin 3 × I) I K :=
  of fun r t => (if p r.1 r.2 = t then 1 else 0) - (if r.2 = t then 1 else 0)

private theorem delta_apply {I : Type} [Fintype I] [DecidableEq I]
    (p : Fin 3 → I → I) (v : I → K) (i : Fin 3) (X : I) :
    (delta p *ᵥ v) (i,X) = v (p i X) - v X := by
  simp [delta,mulVec,dotProduct,sub_mul,sum_sub_distrib]

private theorem diff_row (i : Fin 3) (v : Outside → K) :
    (fun Z => v (outsideMove i Z) - v Z) ∈ (delta outsideMove)ᵀ.mulVecLin.range := by
  refine ⟨fun r => if i = r.1 then v r.2 else 0,?_⟩
  funext Z
  have he (X : Outside) : outsideMove i X = Z ↔ X = outsideMove i Z := by
    have hh (Y : Outside) : outsideMove i (outsideMove i Y) = Y :=
      Subtype.ext (move_twice i Y.val)
    exact ⟨fun h => by rw [← h,hh],fun h => by rw [h,hh]⟩
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [delta,sub_mul,sum_sub_distrib,he]
  intro j _ hj
  simp [hj.symm]

private def splitSpace (F : Submodule K (Mid → K)) (G : Submodule K (Outside → K)) :
    Submodule K (Word 8 → K) where
  carrier := {v | v ∅ = 0 ∧ (fun Z : Mid => v Z.val) ∈ F ∧ (fun Z : Outside => v Z.val) ∈ G}
  zero_mem' := ⟨rfl,F.zero_mem,G.zero_mem⟩
  add_mem' := fun {v w} hv hw =>
    ⟨by simp [hv.1, hw.1],F.add_mem hv.2.1 hw.2.1,G.add_mem hv.2.2 hw.2.2⟩
  smul_mem' := fun a _ hv =>
    ⟨by simp [hv.1],F.smul_mem a hv.2.1,G.smul_mem a hv.2.2⟩

private theorem split_bound (F : Submodule K (Mid → K)) (G : Submodule K (Outside → K)) :
    finrank K (splitSpace F G) ≤ finrank K F + finrank K G := by
  let L : splitSpace F G →ₗ[K] F × G :=
    { toFun := fun v => (⟨fun Z => v.val Z.val,v.property.2.1⟩,
        ⟨fun Z => v.val Z.val,v.property.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    funext X
    by_cases hx : X = ∅
    · subst X
      exact v.property.1
    by_cases hz : X.card = 4
    · exact congrFun (congrArg (fun p : F × G => p.1.val) hv) ⟨X,hz⟩
    exact congrFun (congrArg (fun p : F × G => p.2.val) hv) ⟨X,hx,hz⟩
  simpa only [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

private abbrev Square := Matrix (Word 8) (Word 8) K

private theorem fixed_part (A : Square)
    (hz : ∀ X, A ∅ X = 0) (hc : ∀ X, (fun Z : Mid => A Z.val X) ∈ V) :
    finrank K ((delta move).mulVecLin.domRestrict A.mulVecLin.range).ker ≤
      finrank K fixed + finrank K (delta outsideMove).mulVecLin.ker := by
  have hr : A.mulVecLin.range ≤ splitSpace V ⊤ := by
    rw [range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    exact ⟨hz X,hc X,Submodule.mem_top⟩
  rw [← Submodule.finrank_map_subtype_eq]
  refine le_trans (Submodule.finrank_mono ?_) (split_bound fixed (delta outsideMove).mulVecLin.ker)
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨he,hm,_⟩ := hr v.property
  have hw (i : Fin 3) (X : Word 8) : v.val (move i X) = v.val X := by
    change v ∈ ((delta move).mulVecLin.domRestrict A.mulVecLin.range).ker at hv
    rw [LinearMap.mem_ker,LinearMap.domRestrict_apply,mulVecLin_apply] at hv
    have hp := congrFun hv (i,X)
    rw [delta_apply] at hp
    exact sub_eq_zero.mp hp
  refine ⟨he,⟨hm,fun i X => hw i X.val⟩,LinearMap.mem_ker.mpr ?_⟩
  funext ⟨i,X⟩
  rw [mulVecLin_apply,delta_apply]
  exact sub_eq_zero.mpr (hw i X.val)

private theorem moving_part (A : Square)
    (he : ∀ i X Z, A (move i X) (move i Z) = A X Z)
    (hz : ∀ X, A X ∅ = 0) (hr : ∀ X, (fun Z : Mid => A X Z.val) ∈ V) :
    (delta move * A).rank ≤ finrank K diffs + (delta outsideMove).rank := by
  have h (i : Fin 3) (X Z : Word 8) :
      (delta move * A) (i,X) Z = A X (move i Z) - A X Z := by
    have ha := he i X (move i Z)
    rw [move_twice] at ha
    simp [mul_apply,delta,sub_mul,sum_sub_distrib,ha]
  rw [← rank_transpose,← rank_transpose (delta outsideMove)]
  refine le_trans (Submodule.finrank_mono ?_) (split_bound diffs (delta outsideMove)ᵀ.mulVecLin.range)
  rw [range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,X⟩,rfl⟩
  rw [show (delta move * A)ᵀ.col (i,X) = (fun Z => A X (move i Z) - A X Z) from
    funext fun Z => by rw [Matrix.col_apply,transpose_apply,h]]
  refine ⟨?_,Submodule.subset_span ⟨i,_,hr X,?_⟩,?_⟩
  · simp [move,hz]
  · rfl
  exact diff_row i (fun Z => A X Z.val)

/-- A common degree bound on rows and columns gives a sharper rank bound
when the binary matrix also commutes with the three involutions. -/
theorem binary_bound {f : Table} (hf : Maximal 8 4 f) :
    (binary (matrix 8 f)).rank ≤ 185 + finrank K fixed + finrank K diffs := by
  let A := binary (matrix 8 f)
  have he (i : Fin 3) (X Z : Word 8) : A (move i X) (move i Z) = A X Z :=
    binary_invariant (matrix_invariant _ _) (tau i) X Z
  have hz (X : Word 8) : A ∅ X = 0 ∧ A X ∅ = 0 := binary_zero (signed_entries hf.1) X
  have hk := fixed_part A (fun X => (hz X).1) (fun X => (binary_support hf X).2)
  have hm := moving_part A he (fun X => (hz X).2) (fun X => (binary_support hf X).1)
  have hw := LinearMap.finrank_range_add_finrank_ker (delta outsideMove).mulVecLin
  rw [finrank_pi,outside_card] at hw
  change (delta outsideMove).rank + _ = _ at hw
  have hu := LinearMap.finrank_range_add_finrank_ker
    ((delta move).mulVecLin.domRestrict A.mulVecLin.range)
  rw [LinearMap.range_domRestrict,← LinearMap.range_comp,← mulVecLin_mul] at hu
  change (delta move * A).rank + _ = A.rank at hu
  change A.rank ≤ _
  omega

end SignMatrixThresholds.Eight
