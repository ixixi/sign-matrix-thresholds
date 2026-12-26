module

public import SignMatrixThresholds.Tables

/-! The precise domain and uniqueness of a weight table. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset

variable {N : ℕ}

theorem realize {a b u : ℕ} (ha : a ≤ N) (_hb : b ≤ N) (hl : base N a b ≤ u)
    (hu : u ≤ min a b) :
    ∃ X Y : Word N, X.card = a ∧ Y.card = b ∧ (X ∩ Y).card = u := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq (show a ≤ (univ : Word N).card by simpa)
  obtain ⟨I,hi,hi'⟩ := exists_subset_card_eq (show u ≤ X.card by omega)
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (show b-u ≤ Xᶜ.card by
    simp only [card_compl,Fintype.card_fin]; unfold base at hl; omega)
  have hd : Disjoint X J := disjoint_left.mpr fun _ h e => mem_compl.mp (hj e) h
  refine ⟨X,I ∪ J,hx,?_,?_⟩
  · rw [card_union_of_disjoint (hd.mono_left hi)]
    omega
  · rw [inter_union_distrib_left, inter_eq_right.mpr hi,
      disjoint_iff_inter_eq_empty.mp hd, union_empty,hi']

private def mark (X Y : Word N) (i : Fin N) := (decide (i ∈ X),decide (i ∈ Y))

private theorem fibers (X Y : Word N) (z : Bool × Bool) :
    Fintype.card {i // mark X Y i = z} =
      match z with
      | (true,true) => (X ∩ Y).card
      | (true,false) => X.card - (X ∩ Y).card
      | (false,true) => Y.card - (X ∩ Y).card
      | (false,false) => N - (X.card + Y.card - (X ∩ Y).card) := by
  rw [Fintype.card_subtype]
  have h₁ := card_sdiff_add_card_inter X Y
  have h₂ := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at h₂
  have h₃ := card_union_add_card_inter X Y
  rcases z with ⟨(_|_),(_|_)⟩ <;> dsimp only
  · have he : univ.filter (fun i => mark X Y i = (false,false)) = (X ∪ Y)ᶜ := by
      ext i; simp [mark]
    rw [he, card_compl,Fintype.card_fin]; omega
  · have he : univ.filter (fun i => mark X Y i = (false,true)) = Y \ X := by
      ext i; simp [mark, and_comm]
    rw [he]; omega
  · have he : univ.filter (fun i => mark X Y i = (true,false)) = X \ Y := by
      ext i; simp [mark]
    rw [he]; omega
  · have he : univ.filter (fun i => mark X Y i = (true,true)) = X ∩ Y := by
      ext i; simp [mark]
    rw [he]

theorem same_orbit {X Y U V : Word N} (hx : X.card = U.card) (hy : Y.card = V.card)
    (hu : (X ∩ Y).card = (U ∩ V).card) :
    ∃ e : Equiv.Perm (Fin N), X.map e.toEmbedding = U ∧ Y.map e.toEmbedding = V := by
  let f := mark X Y
  let g := mark U V
  let F (z : Bool × Bool) : {i // f i = z} ≃ {i // g i = z} :=
    Fintype.equivOfCardEq (by unfold f g; rw [fibers,fibers,hx,hy,hu])
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv g))
  have he (i : Fin N) : g (e i) = f i := (F (f i) ⟨i,rfl⟩).property
  have h (i : Fin N) : (i ∈ U ↔ e.symm i ∈ X) ∧ (i ∈ V ↔ e.symm i ∈ Y) := by
    have hi := he (e.symm i)
    rw [e.apply_symm_apply] at hi
    simpa [g,f,mark] using hi
  exact ⟨e,Finset.ext fun i => mem_map_equiv.trans (h i).1.symm,
    Finset.ext fun i => mem_map_equiv.trans (h i).2.symm⟩

theorem invariant_iff_table (A : Mat N) :
    (Invariant A ∧ ∀ X Y, Sign (A X Y)) ↔ ∃ f : Table, Signed N f ∧ matrix N f = A := by
  classical
  constructor
  · rintro ⟨hi,hs⟩
    let ok (a b u : ℕ) := a ≤ N ∧ b ≤ N ∧ base N a b ≤ u ∧ u ≤ min a b
    have existsPair (a b u : ℕ) (h : ok a b u) :
        ∃ X Y : Word N, X.card = a ∧ Y.card = b ∧ (X ∩ Y).card = u :=
      realize h.1 h.2.1 h.2.2.1 h.2.2.2
    choose P Q hp using existsPair
    let f : Table := fun a b u => if h : ok a b u then A (P a b u h) (Q a b u h) else 1
    refine ⟨f,?_,?_⟩
    · intro a _ b _ i _
      unfold line f
      split
      · exact hs _ _
      · exact Or.inl rfl
    · ext X Y
      have h : ok X.card Y.card (X ∩ Y).card :=
        ⟨weight_le X, weight_le Y, intersection_bounds X Y⟩
      obtain ⟨hx,hy,hu⟩ := hp _ _ _ h
      obtain ⟨e,he,hf⟩ := same_orbit hx hy hu
      simp only [matrix, Matrix.of_apply, f, dite_eq_left h]
      exact (hi e _ _).symm.trans (by rw [he,hf])
  · rintro ⟨f,hf,rfl⟩
    exact ⟨matrix_invariant _ _,signed_entries hf⟩

theorem table_unique {f g : Table} (h : matrix N f = matrix N g)
    {a b u : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hl : base N a b ≤ u) (hu : u ≤ min a b) :
    f a b u = g a b u := by
  obtain ⟨X,Y,rfl,rfl,rfl⟩ := realize ha hb hl hu
  exact congrArg (fun A : Mat N => A X Y) h

end SignMatrixThresholds
