module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Sharp bounds and rigidity for finite sign windows. -/

@[expose] public section

namespace SignMatrixThresholds
open Finset

/-- The two possible signs, viewed as integers. -/
def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem Sign.mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [Sign]

theorem Sign.pow {x : ℤ} (hx : Sign x) (i : ℕ) : Sign (x^i) := by
  rcases hx with rfl|rfl
  · exact Or.inl (one_pow i)
  · exact neg_one_pow_eq_or _ _

theorem Sign.ne {x : ℤ} (hx : Sign x) : x ≠ 0 := by
  rcases hx with rfl|rfl <;> decide

/-- Only indices from 0 through k are used. -/
def Signs (k : ℕ) (a : ℕ → ℤ) : Prop := ∀ i ≤ k, Sign (a i)

/-- The normalized difference, with positive coefficient at the left endpoint. -/
def contrast (m : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (m+1), (-1)^i * (m.choose i : ℤ) * a i

theorem forward_difference (m : ℕ) (a : ℕ → ℤ) :
    (∑ i ∈ range (m+1), (-1)^(m-i) * (m.choose i : ℤ) * a i) =
    (-1)^m * contrast m a := by
  rw [contrast, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := mem_range.mp hi |> Nat.le_of_lt_succ
  have h : (-1 : ℤ)^m = (-1)^(m-i) * (-1)^i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [h]
  rcases neg_one_pow_eq_or ℤ i with e|e <;> rw [e] <;> ring

private theorem one_side {m : ℕ} {a : ℕ → ℤ} (ha : Signs m a)
    {s : ℤ} (hs : Sign s) : s * contrast m a ≤ 2^m ∧
    (s * contrast m a = 2^m ↔ ∀ i ≤ m, a i = (-1)^i * s) := by
  have ht : (∑ i ∈ range (m+1), (m.choose i : ℤ)) = 2^m := by
    exact_mod_cast Nat.sum_range_choose m
  have hb : ∀ i ∈ range (m+1), s * ((-1)^i * (m.choose i : ℤ) * a i) ≤ m.choose i := by
    intro i hi
    have hc := Int.natCast_nonneg (m.choose i)
    rcases hs with rfl|rfl <;>
      rcases ha i (Nat.le_of_lt_succ (mem_range.mp hi)) with t|t <;>
      rcases neg_one_pow_eq_or ℤ i with u|u <;> rw [t, u] <;> linarith
  rw [contrast, mul_sum, ← ht]
  refine ⟨sum_le_sum hb, ?_⟩
  rw [sum_eq_sum_iff_of_le hb]
  simp only [mem_range, Nat.lt_succ_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hc := Int.natCast_pos.mpr (Nat.choose_pos hi)
  rcases hs with rfl|rfl <;> rcases ha i hi with t|t <;>
    rcases neg_one_pow_eq_or ℤ i with u|u <;> rw [t, u] <;> constructor <;> intro <;> linarith

/-- The exact equality case, including m = 0. -/
theorem difference_bound {m : ℕ} {a : ℕ → ℤ} (ha : Signs m a) :
    |contrast m a| ≤ 2^m ∧
    (|contrast m a| = 2^m ↔ ∀ i ≤ m, a i = (-1)^i * a 0) := by
  obtain ⟨hp, ep⟩ := one_side ha (s := 1) (Or.inl rfl)
  obtain ⟨hn, en⟩ := one_side ha (s := -1) (Or.inr rfl)
  rw [abs_eq (by positivity : (0 : ℤ) ≤ 2^m)]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  constructor
  · rintro (h|h)
    · have hh := ep.mp (by linarith)
      rw [hh 0 (by omega)]
      simpa using hh
    · have hh := en.mp (by linarith)
      rw [hh 0 (by omega)]
      simpa using hh
  · intro h
    have t := (one_side ha (ha 0 (by omega))).2.mpr h
    rcases ha 0 (by omega) with e|e <;> rw [e] at t
    · left; linarith
    · right; linarith

/-- Relate the left-positive convention to the iterated unit-step operator. -/
theorem iter_difference (m h : ℕ) (a : ℕ → ℤ) :
    (fwdDiff 1)^[m] a h = (-1)^m * contrast m (fun i => a (h+i)) := by
  rw [fwdDiff_iter_eq_sum_shift, ← forward_difference]
  simp [smul_eq_mul]

theorem iter_difference_bound {m h : ℕ} {a : ℕ → ℤ} (ha : Signs m (fun i => a (h+i))) :
    |(fwdDiff 1)^[m] a h| ≤ 2^m ∧
    (|(fwdDiff 1)^[m] a h| = 2^m ↔ ∀ i ≤ m, a (h+i) = (-1)^i * a h) := by
  rw [iter_difference, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [Nat.add_zero] using difference_bound ha

theorem signed_choose {m : ℕ} (hp : (m+1).Prime) {i : ℕ} (hi : i ≤ m) :
    (-1 : ZMod (m+1))^i * m.choose i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hp.dvd_choose_self (Nat.succ_ne_zero i) (by omega))
    rw [Nat.choose_succ_succ, Nat.cast_add] at h
    rw [pow_succ, show (↑(m.choose (i+1)) : ZMod (m+1)) = -(m.choose i : ZMod (m+1)) from
      eq_neg_of_add_eq_zero_right h]
    simpa using ih (by omega)

theorem zero_iff_constant {m : ℕ} {a : ℕ → ℤ} (ha : Signs m a) (hm : 2 ≤ m)
    (hp : (m+1).Prime) : contrast m a = 0 ↔ ∀ i ≤ m, a i = a 0 := by
  constructor
  · intro h
    have hsum : (∑ i ∈ range (m+1), (a i : ZMod (m+1))) = 0 := by
      have hh := congrArg (Int.cast : ℤ → ZMod (m+1)) h
      simp only [contrast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Int.cast_zero] at hh
      refine Eq.trans (sum_congr rfl fun i hi => ?_) hh
      rw [signed_choose hp (Nat.le_of_lt_succ (mem_range.mp hi)), one_mul]
    let t := (range (m+1)).filter (fun i => a i = -1)
    have hcount : (∑ i ∈ range (m+1), (a i : ZMod (m+1))) =
        ((m+1 : ℕ) : ZMod (m+1)) - 2 * t.card := by
      calc
        _ = ∑ i ∈ range (m+1), (1 - 2 * (if a i = -1 then 1 else 0) : ZMod (m+1)) := by
          refine sum_congr rfl fun i hi => ?_
          rcases ha i (Nat.le_of_lt_succ (mem_range.mp hi)) with e|e <;> norm_num [e]
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_filter]; simp [t]
    rw [hsum, ZMod.natCast_self, zero_sub, eq_comm, neg_eq_zero, show (2 : ZMod (m+1)) = ((2 : ℕ) : ZMod (m+1)) from Nat.cast_ofNat.symm,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hcount
    have ht : m + 1 ∣ t.card := (hp.dvd_mul.mp hcount).resolve_left
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
    by_cases hz : t.card < m + 1
    · have hnone := card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt ht hz)
      have hone : ∀ i ≤ m, a i = 1 := by
        intro i hi
        refine (ha i hi).resolve_right fun e => ?_
        have hi' : i ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega), e⟩
        simp [hnone] at hi'
      exact fun i hi => (hone i hi).trans (hone 0 (by omega)).symm
    · have hall : t = range (m+1) := eq_of_subset_of_card_le (filter_subset _ _) (by
        rw [card_range]; omega)
      have hneg : ∀ i ≤ m, a i = -1 := fun i hi =>
        (mem_filter.mp (show i ∈ t by rw [hall]; exact mem_range.mpr (by omega))).2
      exact fun i hi => (hneg i hi).trans (hneg 0 (by omega)).symm
  · intro h
    calc
      _ = (∑ i ∈ range (m+1), (-1)^i * (m.choose i : ℤ)) * a 0 := by
        rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = 0 := by rw [Int.alternating_sum_range_choose_of_ne (by omega), zero_mul]

/-- All consecutive m-th differences are divisible by the largest possible magnitude. -/
def Windows (m k : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ h, h + m ≤ k → (2 : ℤ)^m ∣ contrast m (fun i => a (h+i))

theorem windows_of_pattern {m k : ℕ} {a : ℕ → ℤ} (ha : Signs k a) (hm : 0 < m)
    {s : ℤ} (hs : Sign s) (h : ∀ i ≤ k, a i = s^i * a 0) : Windows m k a := by
  intro j hj
  have he : ∀ i ≤ m, a (j+i) = s^i * a j := by
    intro i hi
    rw [h (j+i) (by omega), h j (by omega), pow_add]
    ring
  rcases hs with rfl|rfl
  · have hc : contrast m (fun i => a (j+i)) = 0 := by
      calc
        _ = (∑ i ∈ range (m+1), (-1)^i * (m.choose i : ℤ)) * a j := by
          rw [sum_mul]
          exact sum_congr rfl fun i hi => by simp only [he i (Nat.le_of_lt_succ (mem_range.mp hi)), one_pow, one_mul]
        _ = 0 := by rw [Int.alternating_sum_range_choose_of_ne (by omega), zero_mul]
    exact hc ▸ dvd_zero _
  · have ht : Signs m (fun i => a (j+i)) := fun i hi => ha _ (by omega)
    have he' := (difference_bound ht).2.mpr (by simpa using he)
    rcases (abs_eq (by positivity)).mp he' with t|t
    · exact dvd_of_eq t.symm
    · rw [t]; exact dvd_neg.mpr (dvd_refl _)

theorem windows_iff {m k : ℕ} {a : ℕ → ℤ} (ha : Signs k a) (hm : 2 ≤ m)
    (hp : (m+1).Prime) (hk : m ≤ k) :
    Windows m k a ↔ ∃ s : ℤ, Sign s ∧ ∀ i ≤ k, a i = s^i * a 0 := by
  refine ⟨fun hw => ?_, fun ⟨s,hs,h⟩ => windows_of_pattern ha (by omega) hs h⟩
  have localMode : ∀ j, j + m ≤ k →
      ∃ t : ℤ, Sign t ∧ ∀ i ≤ m, a (j+i) = t^i * a j := by
    intro j hj
    have ht : Signs m (fun i => a (j+i)) := fun i hi => ha _ (by omega)
    by_cases hz : contrast m (fun i => a (j+i)) = 0
    · exact ⟨1, Or.inl rfl, by simpa using (zero_iff_constant ht hm hp).mp hz⟩
    · have he := le_antisymm (difference_bound ht).1
        (Int.le_of_dvd (abs_pos.mpr hz) (by
          rcases le_total (0 : ℤ) (contrast m (fun i => a (j+i))) with h|h
          · rw [abs_of_nonneg h]; exact hw j hj
          · rw [abs_of_nonpos h]; exact dvd_neg.mpr (hw j hj)))
      exact ⟨-1, Or.inr rfl, by simpa using (difference_bound ht).2.mp he⟩
  obtain ⟨s,hs,h0⟩ := localMode 0 (by omega)
  simp only [zero_add] at h0
  refine ⟨s,hs,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hnm : n ≤ m
    · exact h0 n hnm
    let j := n - m
    have hj : j + m = n := by omega
    obtain ⟨t,ht,he⟩ := localMode j (by omega)
    have h1 := he 1 (by omega)
    rw [pow_one] at h1
    have eq : t = s := by
      apply mul_right_cancel₀ (ha j (by omega)).ne
      rw [← h1, ih (j+1) (by omega) (by omega), ih j (by omega) (by omega), pow_succ]
      ring
    rw [← hj, he m le_rfl, eq, ih j (by omega) (by omega), pow_add]
    ring

end SignMatrixThresholds
