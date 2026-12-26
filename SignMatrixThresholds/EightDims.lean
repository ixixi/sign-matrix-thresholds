module

public import SignMatrixThresholds.EightDimsDefs

/-! Binary elimination on the middle layer. A bit in position n indexes the subset
with membership mask n. In the transposed calculation the index is complemented.
All finite checks reduce in the kernel. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Binary

private def word (n : ℕ) : Word 8 := Finset.univ.filter fun i => n.testBit i.val

private theorem mem_word (i : Fin 8) (n : ℕ) : i ∈ word n ↔ n.testBit i.val = true := by
  simp [word]

private theorem words (X : Word 8) : ∃ n : ℕ, n < 256 ∧ word n = X := by
  let f : Fin 256 → Word 8 := fun n => word n.val
  have h : Function.Injective f := by
    intro a b he
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 8
    · let i : Fin 8 := ⟨k,hk⟩
      change a.val.testBit i.val = b.val.testBit i.val
      rw [Bool.eq_iff_iff,← mem_word,← mem_word,show word a.val = word b.val from he]
    have hl : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 2 > 0) (show 8 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hl),Nat.testBit_lt_two_pow (b.isLt.trans_le hl)]
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨h,by simp [Word]⟩
  obtain ⟨n,hn⟩ := hb.surjective X
  exact ⟨n.val,n.isLt,hn⟩

private def wt8 (n : ℕ) :=
  (n.testBit 0).toNat + (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat +
  (n.testBit 4).toNat + (n.testBit 5).toNat + (n.testBit 6).toNat + (n.testBit 7).toNat

private theorem card_word (n : ℕ) : (word n).card = wt8 n := by
  have h (b : Bool) : (if b = true then 1 else 0 : ℕ) = b.toNat := by cases b <;> rfl
  simp only [word,Finset.card_filter,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,h,wt8,add_assoc]
  rfl

private def part (i : Fin 3) (n : ℕ) (j : Fin 8) :=
  if n.testBit (tau i j).val then 2 ^ j.val else (0 : ℕ)

private def swap (i : Fin 3) (n : ℕ) :=
  part i n 0 ||| part i n 1 ||| part i n 2 ||| part i n 3 |||
    part i n 4 ||| part i n 5 ||| part i n 6 ||| part i n 7

private theorem swap_word (i : Fin 3) (n : ℕ) :
    word (swap i n) = (word n).map (tau i).toEmbedding := by
  have hp (j k : Fin 8) :
      (part i n j).testBit k.val = (n.testBit (tau i j).val && decide (j = k)) := by
    simp only [part,← Fin.val_inj]
    split <;> simp_all [Nat.testBit_two_pow]
  ext j
  rw [mem_word,Finset.mem_map_equiv,mem_word]
  have he : (tau i).symm j = tau i j := (Equiv.symm_apply_eq _).mpr (tau_self i j).symm
  rw [he,Bool.eq_iff_iff.symm]
  simp only [swap,Nat.testBit_or,hp]
  fin_cases j <;> simp

/- Packing the incidence matrix. Each coordinate mask contains a one at every
index where the corresponding element belongs to the subset. -/
private def coord : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | _ => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000

private def layerMask : ℕ :=
  0x1011601161668011616681668688001161668166868801668688068808000

private def smallMask : ℕ :=
  0xfffefee8fee8e880fee8e880e8808000fee8e880e8808000e880800080000000

set_option maxHeartbeats 2000000 in
private theorem masks :
    (List.range 256).all (fun n =>
      (layerMask.testBit n == decide (wt8 n = 4)) &&
      (smallMask.testBit (255 ^^^ n) == decide (wt8 n ≤ 3)) &&
      (List.range 8).all (fun i => (coord i).testBit n == n.testBit i)) = true := by
  decide +kernel

private theorem mask_spec {n : ℕ} (hn : n < 256) :
    layerMask.testBit n = decide (wt8 n = 4) ∧
    smallMask.testBit (255 ^^^ n) = decide (wt8 n ≤ 3) ∧
    ∀ i < 8, (coord i).testBit n = n.testBit i := by
  simpa [List.all_eq_true,and_assoc] using List.all_eq_true.mp masks n (List.mem_range.mpr hn)

private def lit (t i : ℕ) := if t.testBit i then coord i else 2^256 - 1

private def col (t : ℕ) :=
  lit t 0 &&& lit t 1 &&& lit t 2 &&& lit t 3 &&&
    lit t 4 &&& lit t 5 &&& lit t 6 &&& lit t 7

private theorem lit_spec (t : ℕ) {n : ℕ} (hn : n < 256) (i : ℕ) (hi : i < 8) :
    (lit t i).testBit n = true ↔ t.testBit i = true → n.testBit i = true := by
  unfold lit
  split
  · simp_all [(mask_spec hn).2.2 i hi]
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hn]
  simp_all

private theorem col_spec (t : ℕ) {n : ℕ} (hn : n < 256) :
    (col t).testBit n = true ↔ word t ⊆ word n := by
  rw [Finset.subset_iff]
  simp (disch := decide) only [col,Nat.testBit_and,Bool.and_eq_true,lit_spec t hn,mem_word,
    Fin.forall_fin_succ,and_assoc,IsEmpty.forall_iff,and_true]
  rfl

private theorem compl_word (n : ℕ) : word (255 ^^^ n) = (word n)ᶜ := by
  ext i
  have h : (255 : ℕ).testBit i.val = true := by
    rw [show (255 : ℕ) = 2^8-1 by rfl,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true i.isLt
  simp [mem_word,Nat.testBit_xor,h]

private def row (x : ℕ) := col (255 ^^^ x) &&& smallMask

private theorem row_spec (x : ℕ) {t : ℕ} (ht : t < 256) (ht' : (word t).card ≤ 3) :
    (row x).testBit (255 ^^^ t) = true ↔ word t ⊆ word x := by
  rw [card_word] at ht'
  rw [row,Nat.testBit_and,(mask_spec ht).2.1,decide_eq_true ht',Bool.and_true,
    col_spec _ (Nat.xor_lt_two_pow (show 255 < 2^8 by decide) ht),
    compl_word,compl_word,Finset.compl_subset_compl]

/- A row consists of a pivot index and a packed vector. Eliminate from left
to right and append each nonzero remainder, using its top bit as pivot. -/
private abbrev BasisRows := List (ℕ × ℕ)

private def eliminate (b : BasisRows) (x : ℕ) :=
  b.foldl (fun v p => if v.testBit p.1 then v ^^^ p.2 else v) x

private def extend (b : BasisRows) (x : ℕ) : BasisRows :=
  let r := eliminate b x
  if r = 0 then b else b ++ [(r.log2,r)]

private def echelon (xs : List ℕ) : BasisRows := xs.foldl extend []

private def points := (List.range 256).filter (fun x => wt8 x == 4)

private def terms := (List.range 256).filter (fun t => decide (wt8 t ≤ 3))

private def triples (xs : List ℕ) (f : Fin 3 → ℕ → ℕ) :=
  xs.flatMap fun x => [f 0 x,f 1 x,f 2 x]

private def dc (i : Fin 3) (t : ℕ) := (col (swap i t) ^^^ col t) &&& layerMask

private def dr (i : Fin 3) (x : ℕ) := row (swap i x) ^^^ row x

private def samples := [15,23,29,51,53,54,60,83,85,99,101,113,116]

private def fixedRows := triples points dr ++ samples.map row

private def diffCols := triples terms dc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem diff_count : (echelon diffCols).length ≤ 40 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem fixed_span :
    points.all (fun x => eliminate (echelon fixedRows) (row x) == 0) = true := by
  decide +kernel

/- Elimination preserves every property closed under binary sums and containing
zero. It therefore works both for span membership and for linear equations. -/
private theorem elim_iff (P : ℕ → Prop)
    (ha : ∀ x y, P x → P y → P (x ^^^ y)) (b : BasisRows)
    (hb : ∀ p ∈ b, P p.2) (x : ℕ) : P (eliminate b x) ↔ P x := by
  unfold eliminate
  induction b generalizing x with
  | nil => rfl
  | cons a b ih =>
    rw [List.foldl_cons,ih (fun p hp => hb p (List.mem_cons_of_mem _ hp))]
    have hp := hb a List.mem_cons_self
    split
    · exact ⟨fun h => by simpa [Nat.xor_assoc] using ha _ _ h hp,fun h => ha _ _ h hp⟩
    rfl

private theorem extend_iff (P : ℕ → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x ^^^ y)) (b : BasisRows) (x : ℕ) :
    (∀ p ∈ extend b x, P p.2) ↔ (∀ p ∈ b, P p.2) ∧ P x := by
  unfold extend
  dsimp only
  split
  next h =>
    refine ⟨fun hb => ⟨hb,(elim_iff P ha b hb x).mp ?_⟩,And.left⟩
    rwa [h]
  simp only [List.forall_mem_append,List.forall_mem_singleton]
  exact and_congr_right fun hb => elim_iff P ha b hb x

private theorem echelon_iff (P : ℕ → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x ^^^ y)) (xs : List ℕ) :
    (∀ p ∈ echelon xs, P p.2) ↔ ∀ x ∈ xs, P x := by
  suffices aux : ∀ b : BasisRows,
      (∀ p ∈ xs.foldl extend b, P p.2) ↔ (∀ p ∈ b, P p.2) ∧ ∀ x ∈ xs, P x by
    simpa [echelon] using aux []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons,ih,extend_iff P hz ha,List.forall_mem_cons,and_assoc]

private def bit (x k : ℕ) : K := if x.testBit k then 1 else 0

private theorem bit_add (x y k : ℕ) : bit (x ^^^ y) k = bit x k + bit y k := by
  simp only [bit,Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> decide

private theorem mem_triples {xs : List ℕ} {f : Fin 3 → ℕ → ℕ} {v : ℕ} :
    v ∈ triples xs f ↔ ∃ x ∈ xs, ∃ i, v = f i x := by
  simp only [triples,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ]
  simp only [IsEmpty.exists_iff,or_false]
  rfl

private theorem mem_points {n : ℕ} :
    n ∈ points ↔ n < 256 ∧ (word n).card = 4 := by
  simp [points,card_word]

private theorem mem_terms {n : ℕ} :
    n ∈ terms ↔ n < 256 ∧ (word n).card ≤ 3 := by
  simp [terms,card_word]

/- A packed column acts on the middle layer by reading off the entries at the
corresponding subset indices. -/
private noncomputable def idx (X : Mid) := Classical.choose (words X.val)

private theorem idx_spec (X : Mid) : idx X < 256 ∧ word (idx X) = X.val :=
  Classical.choose_spec (words X.val)

private noncomputable def unpack (v : ℕ) (X : Mid) := bit v (idx X)

private theorem unpack_zero : unpack 0 = 0 := by
  funext X
  simp [unpack,bit]

private theorem unpack_add (x y : ℕ) : unpack (x ^^^ y) = unpack x + unpack y :=
  funext fun X => bit_add x y (idx X)

private theorem unpack_col (t : ℕ) : unpack (col t) = mono (word t) := by
  funext X
  simp only [unpack,bit,col_spec t (idx_spec X).1,(idx_spec X).2,mono]

private theorem swap_subset (i : Fin 3) (X : Mid) (t : ℕ) :
    word (swap i t) ⊆ X.val ↔ word t ⊆ (flipMid i X).val := by
  rw [swap_word,← Finset.map_subset_map (f := (tau i).toEmbedding)
    (s₁ := word t) (s₂ := (flipMid i X).val)]
  have h : (flipMid i X).val.map (tau i).toEmbedding = X.val := by
    ext j
    have he (k) : (tau i).symm k = tau i k := (Equiv.symm_apply_eq _).mpr (tau_self i k).symm
    simp only [flipMid,Finset.mem_map_equiv,he,tau_self]
  rw [h]

private theorem unpack_dc (i : Fin 3) (t : ℕ) :
    unpack (dc i t) = (fun X => mono (word t) (flipMid i X) - mono (word t) X) := by
  have hm : unpack (dc i t) = unpack (col (swap i t) ^^^ col t) := by
    funext X
    have hw : wt8 (idx X) = 4 := by rw [← card_word,(idx_spec X).2,X.property]
    simp only [unpack,dc,bit,Nat.testBit_and,(mask_spec (idx_spec X).1).1,
      decide_eq_true hw,Bool.and_true]
  rw [hm,unpack_add,unpack_col,unpack_col]
  funext X
  simp only [Pi.add_apply,mono,swap_subset,CharTwo.sub_eq_add]

private theorem diff_mem (S : Submodule K (Mid → K))
    (hs : ∀ t ∈ terms, ∀ i, unpack (dc i t) ∈ S) (i : Fin 3)
    (v : Mid → K) (hv : v ∈ V) : (fun X => v (flipMid i X) - v X) ∈ S := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T,hT,rfl⟩ := h
    obtain ⟨t,ht,rfl⟩ := words T
    rw [← unpack_dc]
    exact hs t (mem_terms.mpr ⟨ht,hT⟩) i
  | zero =>
    simp only [Pi.zero_apply,sub_self]
    exact S.zero_mem
  | add x y _ _ hx hy =>
    convert S.add_mem hx hy using 1
    funext X
    simp only [Pi.add_apply]
    abel
  | smul a x _ hx =>
    convert S.smul_mem a hx using 1
    funext X
    simp only [Pi.smul_apply,smul_sub]

theorem diffs_bound : Module.finrank K diffs ≤ 40 := by
  let b := echelon diffCols
  let gen (j : Fin b.length) := unpack (b.get j).2
  let S := Submodule.span K (Set.range gen)
  have hs : ∀ p ∈ b, unpack p.2 ∈ S := by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact Submodule.subset_span ⟨j,rfl⟩
  have hc : ∀ v ∈ diffCols, unpack v ∈ S := by
    refine (echelon_iff (fun v => unpack v ∈ S) ?_ ?_ diffCols).mp hs
    · rw [unpack_zero]
      exact S.zero_mem
    intro x y hx hy
    rw [unpack_add]
    exact S.add_mem hx hy
  have h : diffs ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,v,hv,rfl⟩
    exact diff_mem S (fun t ht j => hc _ (mem_triples.mpr ⟨t,ht,j,rfl⟩)) i v hv
  exact (Submodule.finrank_mono h).trans ((finrank_range_le_card (R := K) gen).trans
    (by rw [Fintype.card_fin]; exact diff_count))

/- A linear combination of monomials gives an additive functional on packed
rows. We only need its values on evaluation rows and swap differences. -/
private theorem row_functional (v : Mid → K) (hv : v ∈ V) :
    ∃ f : ℕ → K, f 0 = 0 ∧ (∀ x y, f (x ^^^ y) = f x + f y) ∧
      ∀ x (h : (word x).card = 4), f (row x) = v ⟨word x,h⟩ := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T,hT,rfl⟩ := h
    obtain ⟨t,ht,rfl⟩ := words T
    refine ⟨fun a => bit a (255 ^^^ t),by simp [bit],fun _ _ => bit_add _ _ _,?_⟩
    intro x hx
    simp only [bit,mono,row_spec x ht hT]
  | zero => exact ⟨fun _ => 0,rfl,fun _ _ => (zero_add 0).symm,fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,hfa,hfx⟩ := hx
    obtain ⟨g,hg,hga,hgy⟩ := hy
    refine ⟨fun a => f a + g a,by simp [hf,hg],?_,?_⟩
    · intro a b
      simp only [hfa,hga]
      abel
    exact fun a ha => congrArg₂ (· + ·) (hfx a ha) (hgy a ha)
  | smul a x _ hx =>
    obtain ⟨f,hf,hfa,hfx⟩ := hx
    exact ⟨fun b => a • f b,by simp [hf],fun b c => by simp only [hfa,smul_add],
      fun b hb => congrArg (a • ·) (hfx b hb)⟩

private theorem sample_card (x : ℕ) (hx : x ∈ samples) : (word x).card = 4 := by
  have he : samples.all (fun n => wt8 n == 4) = true := by decide +kernel
  simpa only [card_word,beq_iff_eq] using List.all_eq_true.mp he x hx

private def sample (j : Fin samples.length) : Mid :=
  ⟨word (samples.get j),sample_card _ (List.get_mem _ _)⟩

private theorem fixed_unique (v : Mid → K) (hv : v ∈ fixed)
    (hz : ∀ j, v (sample j) = 0) : v = 0 := by
  obtain ⟨f,hf,hfa,hfx⟩ := row_functional v hv.1
  have ha (x y : ℕ) (hx : f x = 0) (hy : f y = 0) : f (x ^^^ y) = 0 := by
    rw [hfa,hx,hy,add_zero]
  have h : ∀ p ∈ echelon fixedRows, f p.2 = 0 := by
    apply (echelon_iff (fun n => f n = 0) hf ha fixedRows).mpr
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · obtain ⟨x,hx,i,rfl⟩ := mem_triples.mp hn
      have hx' := (mem_points.mp hx).2
      have hi : (word (swap i x)).card = 4 := by
        rw [swap_word,Finset.card_map,hx']
      have he : (⟨word (swap i x),hi⟩ : Mid) = flipMid i ⟨word x,hx'⟩ :=
        Subtype.ext (swap_word i x)
      rw [dr,hfa,hfx _ hi,hfx _ hx',he,hv.2,CharTwo.add_self_eq_zero]
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    rw [hfx _ (sample_card _ (List.get_mem _ _))]
    exact hz j
  funext X
  obtain ⟨x,hx,he⟩ := words X.val
  have hw : (word x).card = 4 := he ▸ X.property
  have hm := List.all_eq_true.mp fixed_span x (mem_points.mpr ⟨hx,hw⟩)
  have he' : (⟨word x,hw⟩ : Mid) = X := Subtype.ext he
  rw [← he',← hfx]
  apply (elim_iff (fun n => f n = 0) ha _ h _).mp
  rw [beq_iff_eq.mp hm,hf]

theorem fixed_bound : Module.finrank K fixed ≤ 13 := by
  let L : fixed →ₗ[K] Fin samples.length → K :=
    { toFun := fun v j => v.val (sample j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (fixed_unique _ v.property (congrFun hv))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_fin] at hl
  exact hl

def maskLabel (X : Word 8) : ℕ := ∑ i ∈ X, 2^i.val

private theorem encode_word (n : ℕ) (hn : n < 256) :
    maskLabel (word n) = n ∧ (255 ^^^ n) = 255 - n := by
  let val (m i : ℕ) := if m.testBit i then 2^i else 0
  have hm : (List.range 256).all (fun m =>
      (val m 0 + val m 1 + val m 2 + val m 3 + val m 4 + val m 5 + val m 6 + val m 7 == m) &&
      ((255 ^^^ m) == 255 - m)) = true := by
    unfold val
    decide +kernel
  have h := List.all_eq_true.mp hm n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true,beq_iff_eq,val,add_assoc] at h
  simp only [maskLabel,word,Finset.sum_filter,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  exact h

private theorem encode_compl (T : Word 8) : maskLabel Tᶜ = 255 - maskLabel T := by
  obtain ⟨t,ht,rfl⟩ := words T
  have hl : 255 ^^^ t < 256 := Nat.xor_lt_two_pow (show 255 < 2^8 by decide) ht
  rw [← compl_word,(encode_word _ hl).1,(encode_word _ ht).1,(encode_word _ ht).2]

/-- Three optional flips, selected by the bits of e. -/
def act (e : Fin 8) : Equiv.Perm (Fin 8) :=
  (if e.val.testBit 2 then tau 2 else 1) *
  ((if e.val.testBit 1 then tau 1 else 1) * (if e.val.testBit 0 then tau 0 else 1))

set_option maxHeartbeats 1200000 in
theorem flip_group : Function.Injective act ∧
    (∀ i j : Fin 8, act i * act j = act (i ^^^ j)) ∧
    (∀ g, g ∈ Subgroup.closure (Set.range tau) ↔ ∃ i, act i = g) := by
  have hm : ∀ i j x, act i (act j x) = act (i ^^^ j) x := by decide +kernel
  have hp : ∀ i j : Fin 8, act i * act j = act (i ^^^ j) := by
    intro i j
    apply Equiv.ext; intro x
    exact hm i j x
  refine ⟨?_,hp,?_⟩
  · have hi : ∀ i j : Fin 8, (∀ x, act i x = act j x) → i = j := by decide +kernel
    exact fun i j h => hi i j (fun _ => by rw [h])
  intro g
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      fin_cases i
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨4,rfl⟩
    | one => exact ⟨0,rfl⟩
    | mul _ _ _ _ hi hj =>
      obtain ⟨i,rfl⟩ := hi
      obtain ⟨j,rfl⟩ := hj
      exact ⟨_,(hp i j).symm⟩
    | inv _ _ hi =>
      obtain ⟨i,rfl⟩ := hi
      refine ⟨i,eq_inv_of_mul_eq_one_left ?_⟩
      rw [hp,show i ^^^ i = 0 from (by fin_cases i <;> decide)]
      rfl
  rintro ⟨i,rfl⟩
  have ht (j) : tau j ∈ Subgroup.closure (Set.range tau) := Subgroup.subset_closure ⟨j,rfl⟩
  unfold act
  exact Subgroup.mul_mem _ (by split; exact ht _; exact Subgroup.one_mem _)
    (Subgroup.mul_mem _ (by split; exact ht _; exact Subgroup.one_mem _)
      (by split; exact ht _; exact Subgroup.one_mem _))

private def move (i : Fin 8) (x : ℕ) :=
  let a := if i.val.testBit 0 then swap 0 x else x
  let b := if i.val.testBit 1 then swap 1 a else a
  if i.val.testBit 2 then swap 2 b else b

private theorem move_word (i : Fin 8) (x : ℕ) :
    word (move i x) = (word x).map (act i).toEmbedding := by
  unfold move act
  split_ifs <;> simp only [swap_word,Finset.map_map] <;> try rfl
  exact Finset.map_refl.symm

private def least (x : ℕ) := ((List.finRange 8).map (fun i => move i x)).foldr min x

private def leaders := [15,23,29,51,53,54,60,83,85,92,99,101,108,113,116,240]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem orbit_check :
    points.length = 70 ∧ leaders.length = 16 ∧ leaders.Nodup ∧
    points.filter (fun x => x == least x) = leaders ∧
    points.all (fun x =>
      let y := least x
      let ys := (List.finRange 8).map (fun e => move e x)
      leaders.contains y && ys.contains y && ys.all (fun z => decide (y ≤ z ∧ z < 256))) = true := by
  decide +kernel

private theorem least_spec (x : ℕ) (hx : x ∈ points) :
    least x ∈ leaders ∧ (∃ i, move i x = least x) ∧
      ∀ i, least x ≤ move i x ∧ move i x < 256 := by
  have ht := List.all_eq_true.mp orbit_check.2.2.2.2 x hx
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.mem_map,List.mem_finRange,
    true_and,List.all_eq_true,decide_eq_true_eq,and_assoc] at ht
  exact ⟨ht.1,ht.2.1,fun i => ht.2.2 _ ⟨i,rfl⟩⟩

private theorem least_move (x : ℕ) (hx : x ∈ points) (e : Fin 8) :
    maskLabel ((word x).map (act e).toEmbedding) = move e x := by
  rw [← move_word,(encode_word _ ((least_spec _ hx).2.2 e).2).1]

/-- All and only the least labels of the sixteen orbits on the seventy points. -/
theorem orbit_data :
    Fintype.card Mid = 70 ∧ maskLabel {0,1,2,3} = 15 ∧
    ∀ n : ℕ, n ∈ [15,23,29,51,53,54,60,83,85,92,99,101,108,113,116,240] ↔
      ∃ X : Mid, maskLabel X.val = n ∧
        ∀ e, n ≤ maskLabel (X.val.map (act e).toEmbedding) := by
  refine ⟨by unfold Mid; rw [layer_card]; decide,by decide +kernel,?_⟩
  intro n
  change n ∈ leaders ↔ _
  constructor
  · intro hn
    rw [← orbit_check.2.2.2.1,List.mem_filter,beq_iff_eq] at hn
    obtain ⟨h1,h2⟩ := mem_points.mp hn.1
    refine ⟨⟨word n,h2⟩,(encode_word _ h1).1,fun e => ?_⟩
    change n ≤ maskLabel ((word n).map (act e).toEmbedding)
    rw [least_move n hn.1]
    exact hn.2.le.trans ((least_spec n hn.1).2.2 e).1
  rintro ⟨⟨X,hX⟩,rfl,h⟩
  obtain ⟨n,hn,rfl⟩ := words X
  have hp := mem_points.mpr ⟨hn,hX⟩
  obtain ⟨hm,⟨i,hi⟩,hle⟩ := least_spec _ hp
  have hu : maskLabel (word n) ≤ maskLabel ((word n).map (act i).toEmbedding) := h i
  rw [least_move _ hp,hi,(encode_word _ hn).1] at hu
  change maskLabel (word n) ∈ leaders
  rw [(encode_word _ hn).1,hu.antisymm (show least n ≤ n from (hle 0).1)]
  exact hm

private theorem row_least {v : Mid → K} (hv : v ∈ fixed) {f : ℕ → K}
    (hf : ∀ x (h : (word x).card = 4), f (row x) = v ⟨word x,h⟩) (x : ℕ) (hx : x ∈ points) :
    f (row x) = f (row (least x)) := by
  have he (n : ℕ) (hs : (word n).card = 4) (i : Fin 3) : f (row (swap i n)) = f (row n) := by
    have hi : (word (swap i n)).card = 4 := by rw [swap_word,Finset.card_map,hs]
    have h : (⟨word (swap i n),hi⟩ : Mid) = flipMid i ⟨word n,hs⟩ := Subtype.ext (swap_word i n)
    rw [hf _ hi,hf _ hs,h,hv.2]
  obtain ⟨i,hi⟩ := (least_spec x hx).2.1
  rw [← hi]
  have hs := (mem_points.mp hx).2
  unfold move
  split_ifs <;> repeat' first | rfl | rw [he _ (by simp only [swap_word,Finset.card_map,hs])]

private def endpoint (p : ℕ × ℕ) (e k : ℕ) := 2^(if e.testBit k then p.2 else p.1)

private def transversals (a b c d : ℕ × ℕ) :=
  (List.range 16).map (fun e => endpoint a e 0 + endpoint b e 1 + endpoint c e 2 + endpoint d e 3)

/-- Evaluation at a subset given by its eight-bit label (zero off the middle layer). -/
def readMid (v : Mid → K) (n : ℕ) : K :=
  let X := (Finset.univ : Word 8).filter fun i => n.testBit i.val
  if h : X.card = 4 then v ⟨X,h⟩ else 0

private theorem transversal_zero {v : Mid → K} (hv : v ∈ fixed)
    (xs ys : List ℕ) (h : xs.all (fun x => decide (x < 256 ∧ wt8 x = 4)) = true ∧
      (xs.map row).foldr (· ^^^ ·) 0 = 0 ∧ xs.map least = ys) :
    (ys.map (readMid v)).sum = 0 := by
  obtain ⟨f,hf,ha,hh⟩ := row_functional v hv.1
  have he (ns : List ℕ) : (ns.map f).sum = f (ns.foldr (· ^^^ ·) 0) := by
    induction ns with
    | nil => simp [hf]
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.foldr_cons,ih,ha]
  have hr : ys.map (readMid v) = (xs.map row).map f := by
    rw [← h.2.2,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    have hp : x ∈ points := by
      simpa only [mem_points,card_word,decide_eq_true_eq] using List.all_eq_true.mp h.1 x hx
    have hl := (least_spec x hp).1
    rw [← orbit_check.2.2.2.1,List.mem_filter] at hl
    have hc := (mem_points.mp hl.1).2
    change (if h : (word (least x)).card = 4 then v ⟨word (least x),h⟩ else 0) = f (row x)
    rw [dite_eq_left hc,← hh _ hc,row_least hv hh x hp]
  rw [hr,he,h.2.1,hf]

set_option maxHeartbeats 3000000 in
theorem orbit_relations {v : Mid → K} (hv : v ∈ fixed) :
    let w := readMid v
    w 92 = w 51 + w 53 + w 54 + w 60 + w 83 ∧
    w 108 = w 51 + w 53 + w 54 + w 60 + w 99 ∧
    w 240 = w 15 + w 51 + w 60 := by
  have h1 := transversal_zero hv (transversals (0,2) (1,4) (3,7) (5,6))
    [23,29,54,60,83,85,113,116,23,29,85,92,51,53,113,116] (by decide +kernel)
  have h2 := transversal_zero hv (transversals (0,2) (1,4) (3,6) (5,7))
    [23,29,54,60,99,101,113,116,23,29,101,108,51,53,113,116] (by decide +kernel)
  have h3 := transversal_zero hv (transversals (0,4) (1,5) (2,6) (3,7))
    [15,29,29,60,23,85,101,116,23,101,85,116,51,113,113,240] (by decide +kernel)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h1 h2 h3
  have hp (a b : K) (h : a + b = 0) : a = b := by
    rw [← CharTwo.sub_eq_add] at h
    exact sub_eq_zero.mp h
  have he (a : K) : (2 : ℤ) • a = 0 := by rw [two_smul,CharTwo.add_self_eq_zero]
  refine ⟨hp _ _ ?_,hp _ _ ?_,hp _ _ ?_⟩
  · abel_nf at h1 ⊢
    simpa only [he,zero_add,add_zero] using h1
  · abel_nf at h2 ⊢
    simpa only [he,zero_add,add_zero] using h2
  · abel_nf at h3 ⊢
    simpa only [he,zero_add,add_zero] using h3

/- Witnesses for the reverse inequalities. Each pair consists of a pivot label
and a vector. Membership and all identity entries are checked below. -/
private def fixedTest : Fin 13 → ℕ × ℕ := fun i =>
  [(15,0x1000000000000000000000000000000000000000000000000000000008000),
   (23,0x88000000000000008800000088008800000),
   (29,0x600000000000000060000000600060000000),
   (51,0x1000000000008000010001000000000001000100000000008000000000000),
   (53,0x240000010001000000000001000100000000420000000000000),
   (54,0x420000010001000000000001000100000000240000000000000),
   (60,0x1000000001000000010001000000000001000100000001000000000000000),
   (83,0x10080000000000000000100800000000000000000000),
   (85,0x6600000000000000000066000000000000000000000),
   (99,0x1008000000001008000000000000000000000000),
   (101,0x660000000000660000000000000000000000000),
   (113,0x600060000000600000000000000060000000000000000000000000000),
   (116,0x11001100000011000000000000001100000000000000000000000000000)][i.val]!

private def diffTest : Fin 40 → ℕ × ℕ := fun i =>
  [(226,0x400000000000000000000008000020000000028000000280060800000),
   (232,0x10000000000000000000000008000100000000008800000088008000000),
   (202,0x400000000000020000000000040006028000200000048000000),
   (201,0x200000000000020000000000040006028000260000048000000),
   (198,0x40000000000020000000000040006028000020000048000000),
   (139,0x88000000000000008800000088008800000),
   (142,0x408000000000000028000000280040800000),
   (184,0x10000000000008000100000000008000000088008800000),
   (216,0x1000000000000000000008000100000000008800000080008800000),
   (210,0x40000000000000000008000020000000028000000080040800000),
   (225,0x200000000000000000000008000020000000028000000280000800000),
   (209,0x20000000000000000008000020000000028000000008028000000),
   (178,0x400000000008000020000000008000000280040800000),
   (114,0x60000000008800000088060000000),
   (163,0x80000008000000000000808000000008008000000),
   (195,0x8000000000000008000000000000000800008080008000000),
   (204,0x1000000000000000008000000000000000801000080008000000),
   (228,0x1000000000000000000000008000100000000008800000088000800000),
   (212,0x100000000000000000008000100000000008800000008008800000),
   (154,0x420000000000000024008800240088068800000),
   (165,0x200020000000000020002000000000208020800000),
   (197,0x20000000000020000000000040006028000040088040800000),
   (153,0x220000000000060024008800240088068800000),
   (166,0x400020000000000020004008800000208028000000),
   (170,0x4000020000000000020026008800000208028000000),
   (172,0x10000000008000000000100008000000008008000000),
   (120,0x1100000000008800000088008800000),
   (169,0x2000020000000000020020008800000208028000000),
   (150,0x60000000000060000008800000088000000000),
   (106,0x420024008800240088068800000),
   (105,0x240024000000240000068800000),
   (46,0x688068800000),
   (78,0x68800000000068800000),
   (177,0x200000000008000020000000000800000280028000000),
   (180,0x1000000000008000100000000000800000088008800000),
   (141,0x208000000000000020800000208020800000),
   (156,0x1000008000001000000008000000080000800000),
   (58,0x660088008800000),
   (147,0x8008000000008000008000000080000800000),
   (90,0x66008800000000008800000)][i.val]!

private theorem unpack_idx (x : ℕ) (hx : x < 256) (h : (word x).card = 4) :
    idx ⟨word x,h⟩ = x := by
  obtain ⟨hl,he⟩ := idx_spec ⟨word x,h⟩
  exact (encode_word _ hl).1.symm.trans ((congrArg maskLabel he).trans (encode_word _ hx).1)

private theorem in_span (S : Submodule K (Mid → K)) (xs : List ℕ)
    (hs : ∀ x ∈ xs, unpack x ∈ S) (y : ℕ) (hy : eliminate (echelon xs) y = 0) :
    unpack y ∈ S := by
  have ha (x y : ℕ) (hx : unpack x ∈ S) (hy : unpack y ∈ S) : unpack (x ^^^ y) ∈ S := by
    rw [unpack_add]
    exact S.add_mem hx hy
  have hz : unpack 0 ∈ S := by rw [unpack_zero]; exact S.zero_mem
  apply (elim_iff (fun n => unpack n ∈ S) ha _ ((echelon_iff _ hz ha xs).mpr hs) _).mp
  rwa [hy]

private theorem witness_dim {n : ℕ} (b : Fin n → ℕ × ℕ) (S : Submodule K (Mid → K))
    (hs : ∀ i, unpack (b i).2 ∈ S)
    (h : ∀ i, (b i).1 < 256 ∧ wt8 (b i).1 = 4 ∧
       ∀ j, (b j).2.testBit (b i).1 = decide (i = j)) : n ≤ Module.finrank K S := by
  let u (j) : S := ⟨unpack (b j).2,hs j⟩
  suffices hu : LinearIndependent K u by
    simpa using hu.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg i
  have hi : (word (b i).1).card = 4 := (card_word _).trans (h i).2.1
  let X : Mid := ⟨word (b i).1,hi⟩
  have he (j) : (u j).val X = if i = j then 1 else 0 := by
    simp only [u,unpack,X,unpack_idx _ (h i).1 hi,bit,(h i).2.2 j,decide_eq_true_eq]
  have hp := congrArg (fun a : S => a.val X) hg
  simpa [Submodule.coe_sum,Finset.sum_apply,he] using hp

private def vectors := terms.map (fun t => col t &&& layerMask)

private theorem vectors_mem (z : ℕ) (hz : z ∈ vectors) : unpack z ∈ V := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have he : unpack (col t &&& layerMask) = unpack (col t) := by
    funext X
    have hw : wt8 (idx X) = 4 := by rw [← card_word,(idx_spec X).2,X.property]
    simp only [unpack,bit,Nat.testBit_and,(mask_spec (idx_spec X).1).1,
      decide_eq_true hw,Bool.and_true]
  rw [he,unpack_col]
  exact Submodule.subset_span ⟨_,(mem_terms.mp ht).2,rfl⟩

private theorem diffCols_mem (z : ℕ) (hz : z ∈ diffCols) : unpack z ∈ diffs := by
  obtain ⟨t,ht,i,rfl⟩ := mem_triples.mp hz
  exact Submodule.subset_span ⟨i,mono (word t),Submodule.subset_span
    ⟨_,(mem_terms.mp ht).2,rfl⟩,(unpack_dc i t).symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed_dim : Module.finrank K fixed = 13 := by
  refine fixed_bound.antisymm (witness_dim fixedTest fixed ?_ (by decide +kernel))
  have hc : ∀ i, eliminate (echelon vectors) (fixedTest i).2 = 0 ∧
      points.all (fun x => (List.finRange 3).all fun j =>
        (fixedTest i).2.testBit (swap j x) == (fixedTest i).2.testBit x) = true := by
    decide +kernel
  intro i
  refine ⟨in_span V vectors vectors_mem _ (hc i).1,?_⟩
  intro j X
  have hm := idx_spec X
  have hx : idx X ∈ points := mem_points.mpr ⟨hm.1,by rw [hm.2,X.property]⟩
  have hl : swap j (idx X) < 256 := by
    have hb : points.all (fun x => (List.finRange 3).all fun k => decide (swap k x < 256)) =
        true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb _ hx) j
      (List.mem_finRange j))
  have he : idx (flipMid j X) = swap j (idx X) := by
    have hh : word (swap j (idx X)) = (flipMid j X).val := by rw [swap_word,hm.2]; rfl
    obtain ⟨h1,h2⟩ := idx_spec (flipMid j X)
    rw [← (encode_word _ h1).1,h2,← hh,(encode_word _ hl).1]
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (hc i).2 _ hx) j (List.mem_finRange j)
  simp only [unpack,bit,he,beq_iff_eq.mp hh]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem diffs_dim : Module.finrank K diffs = 40 := by
  refine diffs_bound.antisymm (witness_dim diffTest diffs ?_ (by decide +kernel))
  have hc : ∀ i, eliminate (echelon diffCols) (diffTest i).2 = 0 := by decide +kernel
  exact fun i => in_span diffs diffCols diffCols_mem _ (hc i)

end SignMatrixThresholds.Eight
