module

public import SignMatrixThresholds.Edges

/-! Few coordinates suffice to specify the kernel, with an extra gain in odd dimension. -/

@[expose] public section
namespace SignMatrixThresholds.Binary
open Matrix Finset

variable {N h : ℕ} {r s t : Fin N} {q : Edge N → K} {p : Fin N → K}

private theorem propagate (P : Fin N → Prop)
    (hx : ∀ i j u, P i → P j → i ≠ j → u ≠ i → u ≠ j → entry q i u = entry q j u)
    (hs : P s) (ht : P t) (hst : s ≠ t) :
    ∀ i j, P i → P j → i ≠ j → entry q i j = q (edge s t hst) := by
  have ha (j) (hj : P j) (hn : j ≠ s) : entry q s j = q (edge s t hst) := by
    have h₀ : entry q s t = q (edge s t hst) := by rw [entry,dite_eq_left hst]
    by_cases h : j=t
    · rw [h,h₀]
    rw [comm,hx j t s hj ht h hn.symm hst,comm,h₀]
  intro i j hi hj hn
  by_cases hh : j=s
  · subst j
    rw [comm,ha _ hi hn]
  by_cases h : i=s
  · subst i
    exact ha _ hj hh
  rw [hx i s j hi hs h hn.symm hh,ha _ hj hh]

private theorem uniform (hN : 2 ≤ N)
    (hx : ∀ i j u, i ≠ j → u ≠ i → u ≠ j → entry q i u = entry q j u) :
    ∃ v, ∀ e, q e = v := by
  let s : Fin N := ⟨0,by omega⟩
  let t : Fin N := ⟨1,by omega⟩
  have hst : s ≠ t := by simp [s,t]
  have hz := propagate (fun _ => True) (fun i j u _ _ => hx i j u) trivial trivial hst
  refine ⟨q (edge s t hst),?_⟩
  intro e
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp e.property
  have : e = edge a b hab := Subtype.ext he
  have h := hz a b trivial trivial hab
  rw [entry,dite_eq_left hab] at h
  rw [this,h]

variable {d : K}

theorem constant_eval (hN : h ≤ N) (hz : Vanishes h p q d)
    {P Q : K} (hp : ∀ i, p i = P) (hq : ∀ e, q e = Q) :
    (h : K) * P + (h.choose 2 : K) * Q = d := by
  obtain ⟨X,_,hc⟩ := exists_subset_card_eq (show h ≤ (univ : Word N).card by simpa)
  have he := hz X hc
  have hq' : (univ.filter fun e : Edge N => e.val ⊆ X).card = h.choose 2 := by
    simpa [hc] using (card_between (j := 2) (X := X) (empty_subset _) (by simp))
  simpa only [edgeSum,hp,hq,← sum_filter,sum_const,nsmul_eq_mul,hc,hq'] using he

theorem even_kernel (hN : 8 ≤ N) (hz : Vanishes 6 0 q 0) : q = 0 := by
  have hu : ∃ v, ∀ e, q e = v := by
    apply uniform (by omega)
    intro i j u hij hu hu'
    obtain ⟨w,hw,he⟩ := compare hz (by decide) hN hij
    rw [show (((6-1 : ℕ) : K)) = 1 by decide,one_mul,Pi.zero_apply,Pi.zero_apply,sub_self,zero_add] at he
    exact sub_eq_zero.mp ((hw u hu hu').trans he)
  obtain ⟨v,hv⟩ := hu
  have he := constant_eval (by omega) hz (P := 0) (fun _ => rfl) hv
  rw [show ((Nat.choose 6 2 : ℕ) : K) = 1 by decide,one_mul,mul_zero,zero_add] at he
  exact funext fun e => (hv e).trans he

theorem odd_const (hN : h+2 ≤ N) (hh : h=3 ∨ h=7) (hz : Vanishes h p q d) :
    ∃ P, ∀ i, p i = P := by
  let r : Fin N := ⟨0,by omega⟩
  refine ⟨p r,fun i => ?_⟩
  by_cases hi : i=r
  · rw [hi]
  obtain ⟨w,_,hl⟩ := compare hz (by omega) hN hi
  rw [show ((h-1 : ℕ) : K) = 0 by rcases hh with rfl|rfl <;> decide,
    zero_mul,add_zero] at hl
  exact sub_eq_zero.mp hl

theorem unaugmented_kernel (hN : h+2 ≤ N) (hh : h=3 ∨ h=7) (hz : Vanishes h p q d)
    (hstar : ∀ i, entry q r i = 0)
    (hs : s ≠ r) (ht : t ≠ r) (hst : s ≠ t) (he : q (edge s t hst) = 0) :
    q = 0 := by
  have hx (i j u : Fin N) (hi : i ≠ r) (hj : j ≠ r) (hij : i ≠ j) (hu : u ≠ i)
      (hu' : u ≠ j) : entry q i u = entry q j u := by
    obtain ⟨w,hw,_⟩ := compare hz (by omega) hN hij
    have h := hw r hi.symm hj.symm
    rw [comm q i,comm q j,hstar,hstar,sub_self] at h
    exact sub_eq_zero.mp ((hw u hu hu').trans h.symm)
  have hu := propagate (fun v => v ≠ r) hx hs ht hst
  ext e
  obtain ⟨a,b,hab,h'⟩ := card_eq_two.mp e.property
  have : e = edge a b hab := Subtype.ext h'
  have hz' : entry q a b = 0 := by
    by_cases ha : a=r
    · rw [ha,hstar]
    by_cases hb : b=r
    · rw [hb,comm,hstar]
    exact (hu a b ha hb hab).trans he
  rw [entry,dite_eq_left hab] at hz'
  rw [this,hz'];rfl

theorem augmented_kernel (hN : 5 ≤ N) (hn : N%2 ≠ 0) (hz : Vanishes 3 p q d)
    (hstar : ∀ i, ∑ j, entry q i j = 0) : ∃ Q, ∀ e, q e = Q := by
  apply uniform (by omega)
  intro i j u hij hu hu'
  obtain ⟨w,hw,_⟩ := compare hz (by decide) hN hij
  have hs := sum_sdiff_eq_sub (f := fun v => entry q i v - entry q j v)
    (subset_univ ({i,j} : Word N))
  have hh (v) (hv : v ∈ univ \ ({i,j} : Word N)) : entry q i v - entry q j v = w := by
    simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] at hv
    exact hw _ hv.1 hv.2
  have hc : ((N-2 : ℕ) : K) = 1 := by
    rw [show N-2 = (N/2-1)*2+1 by omega,Nat.cast_add,Nat.cast_mul,
      show ((2 : ℕ) : K) = 0 by decide,mul_zero,zero_add,Nat.cast_one]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,card_pair hij,hc,one_mul,sum_sub_distrib,hstar,hstar,
    sum_pair hij,comm q j i] at hs
  have he' (v) : entry q v v = 0 := by simp [entry]
  rw [he',he',sub_self,sub_zero,sub_add_cancel,sub_zero] at hs
  exact sub_eq_zero.mp ((hw u hu hu').trans hs)

end SignMatrixThresholds.Binary

