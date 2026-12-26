module

public import SignMatrixThresholds.TruncationRank

/-! Integer binomial interpolation on translated intervals, retaining congruences. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset

variable {N : ℕ}

theorem binomial_interpolation (f : ℕ → ℤ) (l k : ℕ) :
    ∃ c : ℕ → ℤ, (∀ i, k < i → c i = 0) ∧
      ∀ u, l ≤ u → u ≤ l+k → f u = ∑ i ∈ range (k+1), c i * u.choose i := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun i => if i = 0 then f l else 0,fun i hi => ite_eq_right (by omega),?_⟩
    intro u hu hv
    simp [show u=l by omega]
  | succ k ih =>
    obtain ⟨d,hd,he⟩ := ih (fun n => f (n+1) - f n)
    let F (n : ℕ) := ∑ i ∈ range (k+1), d i * n.choose (i+1)
    let c := fun i => if i = 0 then f l - F l else d (i-1)
    refine ⟨c,fun i hi => by rw [show c i = d (i-1) from ite_eq_right (by omega),hd _ (by omega)],?_⟩
    intro u hu hv
    rw [sum_range_succ',show c 0 = f l - F l from rfl,Nat.choose_zero_right,Nat.cast_one,mul_one]
    change f u = F u + (f l - F l)
    induction u,hu using Nat.le_induction with
    | base => ring
    | succ n hn ih =>
      have h : F (n+1) = (f (n+1)-f n) + F n := by
        rw [he n hn (by omega)]
        simp only [F,Nat.choose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib]
      rw [h]
      linarith [ih (by omega)]

abbrev ZSquare (N : ℕ) := Matrix (Weight N) (Weight N) ℤ
abbrev ZCoeff (N : ℕ) := ℕ → ZSquare N
def rational (C : ZCoeff N) : Coeff N := fun i => (C i).map Int.cast

private theorem int_table {A : Mat N} (h : Invariant A) : ∃ f, matrix N f = A := by
  classical
  let ok (a b u : ℕ) := a ≤ N ∧ b ≤ N ∧ base N a b ≤ u ∧ u ≤ min a b
  have he (a b u : ℕ) (ha : ok a b u) := realize ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  choose X Y hp using he
  refine ⟨fun a b u => if t : ok a b u then A (X a b u t) (Y a b u t) else 0,?_⟩
  ext U V
  have ho : ok U.card V.card (U ∩ V).card := ⟨weight_le _,weight_le _,intersection_bounds _ _⟩
  obtain ⟨hx,hy,hz⟩ := hp _ _ _ ho
  obtain ⟨e,hu,hv⟩ := same_orbit hx hy hz
  simp only [matrix,of_apply,dite_eq_left ho]
  exact (h e _ _).symm.trans (by rw [hu,hv])

def wt (X : Word N) : Weight N := ⟨X.card,Nat.lt_succ_of_le (weight_le X)⟩

theorem integer_representation {A : Mat N} (h : Invariant A) :
    ∃ C : ZCoeff N, Represents (A.map Int.cast) (rational C) := by
  obtain ⟨f,rfl⟩ := int_table h
  choose c hz he using fun a b => binomial_interpolation (f a b) (base N a b) (width N a b)
  let C : ZCoeff N := fun i => of fun a b => c a b i
  refine ⟨C,?_,?_⟩
  · intro i a b hn
    have hw : i ≤ width N a b := by
      by_contra! h'
      simp [rational,C,hz _ _ _ h'] at hn
    unfold width base at hw
    unfold onLayer
    omega
  intro a b X Y
  obtain ⟨hl,hu⟩ := intersection_bounds X.val Y.val
  rw [X.property,Y.property] at hl hu
  have hk : width N a b ≤ N/2 := by unfold width base;omega
  rw [← sum_subset (range_mono (Nat.add_le_add_right hk 1)) (by
    intro i _ hi
    simp only [mem_range] at hi
    simp [rational,C,hz _ _ i (by omega : width N a b < i)])]
  simp only [matrix,map_apply,of_apply,X.property,Y.property,
    he a b _ hl (by unfold width;omega),Int.cast_sum,Int.cast_mul,Int.cast_natCast,rational,C]

def integralAffine (C : ZCoeff N) : Mat N :=
  of fun X Z => C 0 (wt X) (wt Z) + C 1 (wt X) (wt Z) * (X ∩ Z).card

theorem integral_affine {C : ZCoeff N} :
    Invariant (integralAffine C) ∧
      (integralAffine C).map (Int.cast : ℤ → ℚ) = affineMatrix (rational C) := by
  constructor
  · intro e X Z
    have h (Y : Word N) : wt (Y.map e.toEmbedding) = wt Y := Fin.ext (card_map _)
    simp [integralAffine,h,← map_inter]
  ext X Z
  simp [affineMatrix,rational,integralAffine,wt]

def AffineResidue (d : ℤ) (A : Mat N) (P Q : ZSquare N) : Prop :=
  (∀ a b, Q a b ≠ 0 → onLayer N 1 a ∧ onLayer N 1 b) ∧
    ∀ X Z, d ∣ A X Z - (P (wt X) (wt Z) + Q (wt X) (wt Z) * (X ∩ Z).card)

theorem residue_expansion (hN : 2 ≤ N) {A : Mat N} (h : Invariant A) {d : ℤ}
    {P Q : ZSquare N} (ha : AffineResidue d A P Q) :
    ∃ C : ZCoeff N, Represents (A.map Int.cast) (rational C) ∧
      (∀ a b, d ∣ C 0 a b - P a b) ∧ (∀ a b, d ∣ C 1 a b - Q a b) ∧
      (∀ i, 2 ≤ i → ∀ a b, d ∣ C i a b) := by
  let F : ZCoeff N := fun i => if i = 0 then P else if i = 1 then Q else 0
  have hf : Bounded (rational F) := by
    intro i a b hi
    by_cases h₀ : i = 0
    · subst i
      unfold onLayer
      omega
    by_cases h₁ : i = 1
    · subst i
      exact ha.1 a b (by simpa [F,rational] using hi)
    simp [rational,F,h₁,h₀] at hi
  let B := of fun X Z => (A X Z - integralAffine F X Z) / d
  have hb : Invariant B := by
    intro e X Z
    simp only [B,of_apply,h e,integral_affine.1 e]
  obtain ⟨D,hd⟩ := integer_representation hb
  let C : ZCoeff N := fun i => of fun a b => F i a b + d * D i a b
  refine ⟨C,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i a b hi
    by_contra hn
    have h₁ : F i a b = 0 := by
      by_contra hh
      exact hn (hf _ _ _ (by simpa [rational] using hh))
    have h₂ : D i a b = 0 := by
      by_contra hh
      exact hn (hd.1 _ _ _ (by simpa [rational] using hh))
    simp [C,rational,h₁,h₂] at hi
  · intro a b X Z
    have he : A X.val Z.val = integralAffine F X.val Z.val + d * B X.val Z.val := by
      unfold B
      have he' : d ∣ A X.val Z.val - integralAffine F X.val Z.val := ha.2 _ _
      rw [of_apply,Int.mul_ediv_cancel' he']
      ring
    have hh : linearPart (rational F) = rational F := by
      funext i
      by_cases hi : i < 2
      · simp [linearPart,hi]
      ext a b
      simp [linearPart,hi,rational,F,show i ≠ 0 by omega,show i ≠ 1 by omega]
    have hh' := (affine_rep hf hN).2 a b X Z
    rw [hh,← integral_affine.2] at hh'
    rw [map_apply,he,Int.cast_add,Int.cast_mul,← map_apply (f := (Int.cast : ℤ → ℚ)),
      hh',← map_apply (f := (Int.cast : ℤ → ℚ)),hd.2,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [C,rational,map_apply,of_apply,Int.cast_add,Int.cast_mul]
    ring
  · simp [C,F]
  · simp [C,F]
  intro i hi
  simp [C,F,show i ≠ 0 by omega,show i ≠ 1 by omega]


theorem affine_lift_reduction (hN : 8 ≤ N) {A : Mat N} (h : Invariant A) {d : ℤ}
    {P Q : ZSquare N} (ha : AffineResidue d A P Q) :
    ∃ C : ZCoeff N, Represents (A.map Int.cast) (rational C) ∧
      Invariant (integralAffine C) ∧ (∀ X Z, d ∣ A X Z - integralAffine C X Z) ∧
      qrank (integralAffine C) ≤ qrank A := by
  obtain ⟨C,hc,h₀,h₁,_⟩ := residue_expansion (by omega) h ha
  refine ⟨C,hc,integral_affine.1,?_,?_⟩
  · intro X Z
    have hd := dvd_add (h₀ (wt X) (wt Z))
      (dvd_mul_of_dvd_left (h₁ (wt X) (wt Z)) ((X ∩ Z).card : ℤ))
    convert dvd_sub (ha.2 X Z) hd using 1
    simp only [integralAffine,of_apply]
    ring
  rw [qrank,integral_affine.2]
  exact (Nat.le_add_right _ _).trans (truncation_rank hc hN)

end SignMatrixThresholds
