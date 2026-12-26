module

public import SignMatrixThresholds.EightMinors

/-! Window divisibility is equivalent to removing an entire tail of harmonic blocks. -/

@[expose] public section
namespace SignMatrixThresholds
open Finset Matrix
variable {N m k : ℕ} {d : ℤ}

private def value (c : ℕ → ℤ) (l k h : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), c i * (l+h).choose i

private theorem value_step (c : ℕ → ℤ) (l k : ℕ) :
    fwdDiff 1 (value c l (k+1)) = value (fun i => c (i+1)) l k := by
  funext h
  simp only [value,fwdDiff,sum_range_succ' (n := k+1),Nat.choose_zero_right,
    add_sub_add_right_eq_sub,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_assoc,Nat.choose_succ_succ,Nat.cast_add]
  ring

private theorem value_dvd {c : ℕ → ℤ} {l : ℕ}
    (h : ∀ t ≤ k, d ∣ value c l k t) : ∀ i ≤ k, d ∣ c i := by
  induction k generalizing c with
  | zero =>
    intro i hi
    simpa [value,show i=0 by omega] using h 0 le_rfl
  | succ k ih =>
    have he : ∀ i ≤ k, d ∣ c (i+1) := by
      apply ih (c := fun i => c (i+1))
      intro t ht
      rw [← value_step]
      exact dvd_sub (h _ (by omega)) (h t (by omega))
    rintro (_|i) hi
    · have h₀ := h 0 (by omega)
      rw [value,sum_range_succ',Nat.choose_zero_right,Nat.cast_one,mul_one] at h₀
      exact (dvd_add_right (dvd_sum (fun i hi => dvd_mul_of_dvd_left
        (he i (Nat.le_of_lt_succ (mem_range.mp hi))) _))).mp h₀
    exact he i (by omega)

private theorem iter_value (c : ℕ → ℤ) (l : ℕ) (hk : m ≤ k) :
    (fwdDiff 1)^[m] (value c l k) = value (fun i => c (i+m)) l (k-m) := by
  induction m generalizing k c with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply,value_step,ih _ (by omega),Nat.succ_sub_succ_eq_sub]
      simp [Nat.add_assoc]

private theorem value_iff (c : ℕ → ℤ) (l k m : ℕ) :
    (∀ h, h+m ≤ k → d ∣ contrast m (fun i => value c l k (h+i))) ↔
    ∀ i, m ≤ i → i ≤ k → d ∣ c i := by
  by_cases hk : m ≤ k
  swap
  · exact ⟨fun _ _ _ _ => by omega,fun _ _ _ => by omega⟩
  have he (h : ℕ) :
      d ∣ contrast m (fun i => value c l k (h+i)) ↔
        d ∣ value (fun i => c (i+m)) l (k-m) h := by
    rw [← iter_value c l hk,iter_difference]
    rcases neg_one_pow_eq_or ℤ m with e|e <;> simp [e]
  constructor
  · intro hh i him hik
    have ht := value_dvd (c := fun i => c (i+m)) (k := k-m) (l := l) (d := d)
      (fun t ht => (he t).mp (hh t (by omega))) (i-m) (by omega)
    rwa [Nat.sub_add_cancel him] at ht
  intro hd h hh
  apply (he h).mpr
  exact dvd_sum fun i hi => dvd_mul_of_dvd_left
    (hd (i+m) (by omega) (by rw [mem_range] at hi; omega)) _

private theorem bounded_zero {C : ZCoeff N} (hc : Bounded (rational C))
    {a b : Weight N} {i : ℕ} (hi : width N a b < i) : C i a b = 0 := by
  by_contra hn
  have he := hc i a b (by simpa [rational] using hn)
  unfold width base at hi
  unfold onLayer at he
  omega

/-- In every integral expansion of a congruent lift, the same divisibility holds
on the entire coefficient tail, even on lines shorter than the window. -/
theorem common_iff_coeff {A : Mat N} {C : ZCoeff N} {f : Table}
    (hc : Represents (A.map Int.cast) (rational C))
    (hd : ∀ X Y, d ∣ matrix N f X Y - A X Y) :
    Common N m f d ↔ ∀ i, m ≤ i → ∀ a b, d ∣ C i a b := by
  have he (a b : Weight N) (h : ℕ) (hh : h+m ≤ width N a b) :
      d ∣ contrast m (fun i => line N f a b (h+i)) ↔
      d ∣ contrast m (fun i => value (fun j => C j a b) (base N a b) (width N a b) (h+i)) := by
    suffices hz : d ∣ contrast m (fun i => line N f a b (h+i)) -
        contrast m (fun i => value (fun j => C j a b) (base N a b) (width N a b) (h+i)) by
      exact ⟨fun H => by simpa using dvd_sub H hz,fun H => by simpa using dvd_add hz H⟩
    rw [contrast,contrast,← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    rw [mem_range] at hi
    let u := base N a b + (h+i)
    have h₁ : base N a b ≤ u := by unfold u; omega
    have h₂ : u ≤ min a.val b.val := by unfold u; unfold width base at *; omega
    obtain ⟨X,Y,hx,hy,hu⟩ := realize (N := N) (by omega) (by omega) h₁ h₂
    have hr := hc.2 a b ⟨X,hx⟩ ⟨Y,hy⟩
    have hw : width N a b ≤ N/2 := by unfold width base; omega
    rw [← sum_subset (range_mono (Nat.add_le_add_right hw 1)) (by
      intro j _ hj
      rw [mem_range] at hj
      simp [rational,bounded_zero hc.1 (show width N a b < j by omega)])] at hr
    have hval : A X Y = value (fun j => C j a b) (base N a b) (width N a b) (h+i) := by
      apply (Int.cast_injective (α := ℚ))
      simpa only [map_apply,hu,rational,value,Int.cast_sum,Int.cast_mul,Int.cast_natCast,u] using hr
    have := hd X Y
    rwa [matrix,of_apply,hx,hy,hu,hval] at this
  constructor
  · intro H i him a b
    by_cases hi : i ≤ width N a b
    · exact (value_iff _ _ _ _).mp (fun h hh => (he a b h hh).mp
        (H a (by omega) b (by omega) h hh)) i him hi
    rw [bounded_zero hc.1 (lt_of_not_ge hi)]
    exact dvd_zero _
  intro H a ha b hb h hh
  let x : Weight N := ⟨a,by omega⟩
  let y : Weight N := ⟨b,by omega⟩
  exact (he x y h hh).mpr ((value_iff _ _ _ _).mpr (fun i hi _ => H i hi x y) h hh)

/-- All blocks from degree m on vanish precisely when the expansion ends below m. -/
theorem spectral_tail_iff {C : ZCoeff N} (hc : Bounded (rational C)) :
    (∀ j, m ≤ j → spectral (rational C) j = 0) ↔ ∀ i, m ≤ i → ∀ a b, C i a b = 0 := by
  constructor
  · intro hs
    have hw (i : ℕ) (hi : m ≤ i) (hi' : 2*i ≤ N) : weighted (rational C) i = 0 := by
      generalize hr : N/2+1-i = r
      induction r using Nat.strong_induction_on generalizing i with
      | h r ih =>
        have ht := hs i hi
        rw [spectral_step _ hi',sum_eq_zero (fun j hj => ?_),add_zero] at ht
        · exact ht
        rw [mem_Ico] at hj
        rw [ih (N/2+1-j) (by omega) j (by omega) (by omega) rfl,smul_zero]
    intro i hi a b
    by_contra hn
    have he := hc i a b (by simpa [rational] using hn)
    unfold onLayer at he
    have h := congrArg (fun M : Square N => M a b) (hw i hi (by omega))
    simp [weighted,rational,hn,(Nat.choose_pos he.1.1).ne',(Nat.choose_pos he.2.1).ne'] at h
  intro hz j hj
  rw [spectral]
  apply sum_eq_zero
  intro i hi
  have h : weighted (rational C) i = 0 := by
    ext a b
    simp [weighted,rational,hz i (hj.trans (mem_Ico.mp hi).1)]
  rw [h,smul_zero]

/-- A congruent invariant integer matrix whose rational harmonic blocks vanish from m on. -/
def TailLift (N m : ℕ) (f : Table) (d : ℤ) (A : Mat N) : Prop :=
  Invariant A ∧ (∀ X Y, d ∣ matrix N f X Y - A X Y) ∧
  ∃ C : ZCoeff N, Represents (A.map Int.cast) (rational C) ∧
    ∀ j, m ≤ j → spectral (rational C) j = 0

/-- This criterion applies to all integer tables, even with no order-m windows.
Divisibility by zero means equality throughout. -/
theorem harmonic_cutoff {f : Table} :
    Common N m f d ↔ ∃ A, TailLift N m f d A := by
  constructor
  · intro H
    obtain ⟨C,hc⟩ := integer_representation (matrix_invariant N f)
    have hz := (common_iff_coeff hc (f := f) (d := d)
      (fun X Y => by rw [sub_self]; exact dvd_zero _)).mp H
    let D : ZCoeff N := fun i => if i < m then C i else 0
    have hd : Bounded (rational D) := by
      intro i a b hn
      by_cases hi : i < m
      · exact hc.1 i a b (by simpa [D,hi,rational] using hn)
      simp [D,hi,rational] at hn
    let A : Mat N := of fun X Y => ∑ i ∈ range (N/2+1),
      D i (wt X) (wt Y) * ((X ∩ Y).card.choose i : ℤ)
    refine ⟨A,?_,?_,D,⟨hd,?_⟩,(spectral_tail_iff hd).mpr ?_⟩
    · intro e X Y
      simp [A,wt,← map_inter]
    · intro X Y
      have he : matrix N f X Y =
          ∑ i ∈ range (N/2+1), C i (wt X) (wt Y) * ((X ∩ Y).card.choose i : ℤ) := by
        apply (Int.cast_injective (α := ℚ))
        simpa [rational] using hc.2 (wt X) (wt Y) ⟨X,rfl⟩ ⟨Y,rfl⟩
      simp only [A,of_apply,he,← sum_sub_distrib]
      apply dvd_sum
      intro i _
      by_cases hi : i < m
      · simp [D,hi]
      simpa [D,hi] using dvd_mul_of_dvd_left
        (hz i (le_of_not_gt hi) (wt X) (wt Y)) ((X ∩ Y).card.choose i : ℤ)
    · rintro a b ⟨X,hX⟩ ⟨Y,hY⟩
      have ha : wt X = a := Fin.ext hX
      have hb : wt Y = b := Fin.ext hY
      simp [A,rational,ha,hb]
    · intro i hi a b
      simp [D,not_lt.mpr hi]
  rintro ⟨A,_,hd,C,hc,hs⟩
  apply (common_iff_coeff hc hd).mpr
  intro i hi a b
  rw [(spectral_tail_iff hc.1).mp hs i hi]
  exact dvd_zero _

theorem maximal_cutoff {f : Table} (hf : Maximal N m f) (d : ℤ) :
    (∃ A, TailLift N m f d A) ↔ d ∣ (2 : ℤ)^m := by
  rw [← harmonic_cutoff,maximal_gcd hf]

/-- The exact cutoff moduli characterize the maximal sign tables. -/
theorem maximal_iff_cutoff {f : Table} :
    Maximal N m f ↔ Signed N f ∧ ∀ d : ℤ, (∃ A, TailLift N m f d A) ↔ d ∣ (2 : ℤ)^m := by
  refine ⟨fun hf => ⟨hf.1,maximal_cutoff hf⟩,?_⟩
  rintro ⟨hs,hm⟩
  simp_rw [← harmonic_cutoff] at hm
  refine ⟨hs,(hm _).mpr dvd_rfl,?_⟩
  by_contra! hn
  have h : Common N m f 0 := by
    intro a ha b hb h hh
    rw [hn a ha b hb h hh]
  have h' := (hm 0).mp h
  simp at h'

theorem maximal_cutoff_four {f : Table} (hf : Maximal N m f) (hm : 2 ≤ m) :
    ∃ A, TailLift N m f 4 A :=
  (maximal_cutoff hf 4).mpr (pow_dvd_pow 2 hm)

theorem cutoff_no_windows {f : Table} (h : N < 2*m) : ∃ A, TailLift N m f d A := by
  apply harmonic_cutoff.mp
  intro a ha b hb s hs
  unfold width base at hs
  omega

/-- Even removing all high blocks need not suffice to go below the degree-m multiplicity. -/
theorem cutoff_counterexample :
    Maximal 8 4 Eight.signs ∧ (∃ A, TailLift 8 4 Eight.signs 4 A) ∧
    (∀ A, Invariant A → Matches 2 A (matrix 8 Eight.signs) → 242 ≤ qrank A) ∧
    gap 8 4 = 14 ∧ 14 < 242 :=
  ⟨Eight.signs_maximal,(maximal_cutoff Eight.signs_maximal 4).mpr (by decide),
    fun _ => Eight.invariant_lower,by decide,by decide⟩

end SignMatrixThresholds
