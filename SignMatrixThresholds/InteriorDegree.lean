module

public import SignMatrixThresholds.Interpolation

/-! Spectral restrictions from a polynomial bound on the interior lines alone. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N m t i : ℕ}

def InteriorDegree (N m t : ℕ) (f : Table) : Prop :=
  ∀ a b : Weight N, onLayer N m a → onLayer N m b →
    ∃ c : ℕ → ℤ, ∀ u, base N a b ≤ u → u ≤ min a.val b.val →
      f a b u = ∑ i ∈ range (t+1), c i * u.choose i

theorem degree_representation {f : Table} (h : InteriorDegree N m t f) :
    ∃ C : ZCoeff N, Represents ((matrix N f).map Int.cast) (rational C) ∧
      ∀ i, t < i → ∀ a b : Weight N, onLayer N m a → onLayer N m b → C i a b = 0 := by
  have aux (a b : Weight N) : ∃ c : ℕ → ℤ,
      (∀ i, width N a b < i → c i = 0) ∧
      (∀ i, t < i → onLayer N m a → onLayer N m b → c i = 0) ∧
      ∀ u, base N a b ≤ u → u ≤ min a.val b.val →
        f a b u = ∑ i ∈ range (N/2+1), c i * u.choose i := by
    have hk : width N a b ≤ N/2 := by unfold width base;omega
    by_cases hx : t ≤ width N a b ∧ onLayer N m a ∧ onLayer N m b
    · obtain ⟨c,hc⟩ := h a b hx.2.1 hx.2.2
      refine ⟨fun i => if i ≤ t then c i else 0,?_,?_,?_⟩
      · intro i hi;simp only [ite_eq_right (by omega : ¬i ≤ t)]
      · intro i hi _ _;simp only [ite_eq_right hi.not_ge]
      intro u hu hv
      rw [hc u hu hv,← sum_subset (range_mono (by omega : t+1 ≤ N/2+1)) (by
        intro i _ hi
        rw [mem_range] at hi
        simp [show ¬i ≤ t by omega])]
      exact sum_congr rfl fun i hi => by simp only [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    obtain ⟨c,hz,hc⟩ := binomial_interpolation (f a b) (base N a b) (width N a b)
    refine ⟨c,hz,fun i hi ha hb => hz i (by have : ¬t ≤ width N a b := fun e => hx ⟨e,ha,hb⟩;omega),?_⟩
    intro u hu hv
    rw [hc u hu (by unfold width;omega)]
    exact sum_subset (range_mono (Nat.add_le_add_right hk 1)) fun i _ hi => by
      rw [mem_range] at hi
      rw [hz i (by omega),zero_mul]
  choose c hz hl he using aux
  let C : ZCoeff N := fun i => of fun a b => c a b i
  refine ⟨C,⟨?_,?_⟩,fun i hi a b => hl a b i hi⟩
  · intro i a b hn
    have h' : i ≤ width N a b := by
      by_contra! hx
      simp [C,rational,hz a b i hx] at hn
    unfold width base at h'
    unfold onLayer
    omega
  intro a b X Y
  obtain ⟨h₁,h₂⟩ := intersection_bounds X.val Y.val
  rw [X.property,Y.property] at h₁ h₂
  simp only [map_apply,matrix,of_apply,X.property,Y.property,he a b _ h₁ h₂,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast,rational,C]

theorem approx_degree (N m t : ℕ) (f : Table) :
    InteriorDegree N m t (approx N m (t+1) f) := by
  intro a b ha hb
  have hw : a.val ∈ Icc m (N-m) ∧ b.val ∈ Icc m (N-m) := by
    simp only [mem_Icc];unfold onLayer at *;omega
  refine ⟨fun i => phase N f a b * (mode N f a b - 1)^i,?_⟩
  intro u _ _
  rw [approx,ite_eq_left hw,core,ite_eq_left hw,trunc,Finset.mul_sum]
  have he (i : ℕ) : phase N f a b *
      (u.choose i • (if i < t+1 then (mode N f a b - 1)^i else 0)) =
      if i < t+1 then phase N f a b * (mode N f a b - 1)^i * u.choose i else 0 := by
    split_ifs <;> simp;ring
  simp_rw [he]
  rw [← sum_filter]
  apply sum_subset
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  intro i hi hh
  simp only [mem_filter,mem_range] at hi hh
  rw [Nat.choose_eq_zero_of_lt (by omega : u < i),Nat.cast_zero,mul_zero]

private def active (N i : ℕ) := univ.filter fun a : Weight N => onLayer N i a

private theorem card_active (h : 2*i ≤ N) : (active N i).card = N-2*i+1 := by
  have he : (active N i).card = (Icc i (N-i)).card := by
    apply card_bij (fun a _ => a.val)
    · intro a ha
      have := (mem_filter.mp ha).2
      unfold onLayer at this
      rw [mem_Icc];omega
    · exact fun _ _ _ _ e => Fin.ext e
    intro a ha
    rw [mem_Icc] at ha
    exact ⟨⟨a,by omega⟩,mem_filter.mpr ⟨mem_univ _,ha.1,by dsimp;omega⟩,rfl⟩
  rw [he,Nat.card_Icc];omega

theorem full_block_bound {C : Coeff N} (hc : Bounded C) (hi : 2*i ≤ N) :
    (spectral C i).rank ≤ N-2*i+1 := by
  rw [← card_active hi]
  apply rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro a ha
  funext b
  exact of_not_not fun h => ha (mem_filter.mpr ⟨mem_univ _, (spectral_support hc i a b h).1⟩)

theorem corner_bound {C : Coeff N} (hc : Bounded C) (hi : 2*i ≤ N)
    (hm : 2*m ≤ N) (hz : ∀ a b : Weight N, onLayer N m a → onLayer N m b →
      spectral C i a b = 0) :
    (spectral C i).rank ≤ 4*(m-i) := by
  let T := active N i \ active N m
  have ht : T.card = 2*(m-i) := by
    have le (u v : ℕ) (h : v ≤ u) : active N u ⊆ active N v := by
      intro a ha
      have := (mem_filter.mp ha).2
      unfold onLayer at this
      exact mem_filter.mpr ⟨mem_univ _,by unfold onLayer;omega⟩
    unfold T
    rcases le_total i m with h|h
    · rw [card_sdiff_of_subset (le m i h),card_active hi,card_active hm];omega
    rw [sdiff_eq_empty_iff_subset.mpr (le i m h),card_empty];omega
  let L : Square N := of fun a b => if a ∈ T then spectral C i a b else 0
  let R : Square N := of fun a b => if a ∈ T then 0 else spectral C i a b
  have hL : L.rank ≤ T.card := by
    apply rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    exact fun a ha => funext fun b => by change a ∉ T at ha; simp [L,ha]
  have hR : Rᵀ.rank ≤ T.card := by
    apply rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro b hb
    funext a
    change b ∉ T at hb
    change (if a ∈ T then 0 else spectral C i a b) = 0
    split
    · rfl
    next ha =>
      by_contra h
      obtain ⟨h₁,h₂⟩ := spectral_support hc i a b h
      have hx (x : Weight N) (ht : x ∉ T) (hh : onLayer N i x) : onLayer N m x := by
        simpa [T,active,hh] using ht
      exact h (hz a b (hx a ha h₁) (hx b hb h₂))
  rw [rank_transpose] at hR
  have he : spectral C i = L+R := by
    ext a b
    by_cases ha : a ∈ T <;> simp [L,R,ha]
  rw [he]
  exact (rank_add_le _ _).trans (by omega)

end SignMatrixThresholds
