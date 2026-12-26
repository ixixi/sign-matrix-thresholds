module

public import SignMatrixThresholds.Harmonic
public import Mathlib.Tactic.LinearCombination

/-! Quadratic binary functions vanishing on a layer. -/

@[expose] public section
namespace SignMatrixThresholds
namespace Binary
open Matrix Finset
abbrev K := ZMod 2
abbrev Edge (N : ℕ) := Layer N 2

variable {N h : ℕ} {i j t u : Fin N} {p : Fin N → K} {q : Edge N → K}

def edge (i j : Fin N) (h : i ≠ j) : Edge N := ⟨{i,j},by simp [h]⟩

def entry (q : Edge N → K) (i j : Fin N) := if h : i ≠ j then q (edge i j h) else 0

theorem comm (q : Edge N → K) (i j : Fin N) : entry q i j = entry q j i := by
  by_cases h : i=j
  · rw [h]
  rw [entry,entry,dite_eq_left h,dite_eq_left (Ne.symm h)]
  exact congrArg q (Subtype.ext (pair_comm i j))

def edgeSum (q : Edge N → K) (X : Word N) := ∑ e : Edge N, if e.val ⊆ X then q e else 0

theorem sum_star (q : Edge N → K) {X : Word N} (hi : i ∉ X) :
    ∑ j ∈ X, entry q i j = ∑ e : Edge N, if i ∈ e.val ∧ e.val ⊆ insert i X then q e else 0 := by
  rw [← sum_filter]
  have hn (j : Fin N) (hj : j ∈ X) : i ≠ j := fun h => hi (h ▸ hj)
  apply sum_bij (fun j hj => edge i j (hn j hj))
  · intro j hj
    simp [edge,hj]
  · intro j hj k hk he
    have h : j ∈ (edge i k (hn k hk)).val := he ▸ (by simp [edge] : j ∈ (edge i j (hn j hj)).val)
    simpa [edge,(hn j hj).symm] using h
  · intro e he
    obtain ⟨he,hx⟩ := (mem_filter.mp he).2
    obtain ⟨a,b,hab,he'⟩ := card_eq_two.mp e.property
    rw [he'] at he hx
    rcases (show i=a ∨ i=b by simpa using he) with rfl|rfl
    · have hb : b ∈ X := (mem_insert.mp (hx (show b ∈ ({i,b} : Word N) by simp))).resolve_left hab.symm
      exact ⟨b,hb,Subtype.ext he'.symm⟩
    have ha : a ∈ X := (mem_insert.mp (hx (show a ∈ ({a,i} : Word N) by simp))).resolve_left hab
    exact ⟨a,ha,Subtype.ext ((pair_comm i a).trans he'.symm)⟩
  intro j hj
  simp [entry,hn j hj]

private theorem insert_edge (q : Edge N → K) {X : Word N} (hi : i ∉ X) :
    edgeSum q (insert i X) = edgeSum q X + ∑ j ∈ X, entry q i j := by
  rw [sum_star q hi,edgeSum,edgeSum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : i ∈ e.val
  · simp [h,show ¬e.val ⊆ X from fun hs => hi (hs h)]
  have hx : e.val ⊆ insert i X ↔ e.val ⊆ X :=
    ⟨fun h' j hj => (mem_insert.mp (h' hj)).resolve_left (fun t => h (t ▸ hj)),
      fun h' => h'.trans (subset_insert _ _)⟩
  simp [hx,h]

def Vanishes (h : ℕ) (p : Fin N → K) (q : Edge N → K) (d : K) :=
  ∀ X : Word N, X.card = h → (∑ i ∈ X, p i) + edgeSum q X = d

variable {d : K}

private theorem swap (hz : Vanishes h p q d) {X : Word N} (hc : X.card + 1 = h)
    (hi : i ∉ X) (hj : j ∉ X) :
    p i - p j + ∑ t ∈ X, (entry q i t - entry q j t) = 0 := by
  have h₁ := hz (insert i X) (by rw [card_insert_of_notMem hi,hc])
  have h₂ := hz (insert j X) (by rw [card_insert_of_notMem hj,hc])
  rw [sum_insert hi,insert_edge q hi] at h₁
  rw [sum_insert hj,insert_edge q hj] at h₂
  rw [sum_sub_distrib]
  linear_combination h₁ - h₂

private theorem diff_const (hz : Vanishes h p q d) (hh : 2 ≤ h) (hN : h+2 ≤ N)
    (ht : t ≠ i) (ht' : t ≠ j) (hu : u ≠ i) (hu' : u ≠ j) :
    entry q i t - entry q j t = entry q i u - entry q j u := by
  let Z : Word N := {i,j,t,u}
  have hc : Z.card ≤ 4 := by
    have h₀ := card_insert_le i ({j,t,u} : Word N)
    have h₁ := card_insert_le j ({t,u} : Word N)
    have h₂ := card_insert_le t ({u} : Word N)
    rw [card_singleton] at h₂
    unfold Z
    omega
  obtain ⟨X,hx,hw⟩ := exists_subset_card_eq (show h-2 ≤ Zᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  have hn (v) (hv : v ∈ Z) : v ∉ X := fun hv' => (mem_compl.mp (hx hv')) hv
  have hi := hn i (by simp [Z])
  have hj := hn j (by simp [Z])
  have h₁ := hn t (by simp [Z])
  have h₂ := hn u (by simp [Z])
  have h₃ := swap (i := i) (j := j) hz (X := insert t X)
    (by rw [card_insert_of_notMem h₁];omega) (by simp [ht.symm,hi]) (by simp [ht'.symm,hj])
  have h₄ := swap (i := i) (j := j) hz (X := insert u X)
    (by rw [card_insert_of_notMem h₂];omega) (by simp [hu.symm,hi]) (by simp [hu'.symm,hj])
  rw [sum_insert h₁] at h₃
  rw [sum_insert h₂] at h₄
  linear_combination h₃ - h₄

theorem compare (hz : Vanishes h p q d) (hh : 2 ≤ h) (hN : h+2 ≤ N)
    (hij : i ≠ j) :
    ∃ w : K, (∀ t, t ≠ i → t ≠ j → entry q i t - entry q j t = w) ∧
      p i - p j + ((h-1 : ℕ) : K) * w = 0 := by
  let Z : Word N := {i,j}
  obtain ⟨X,hx,hw⟩ := exists_subset_card_eq (show h-1 ≤ Zᶜ.card by
    simp [card_compl,Z,hij];omega)
  have hn (t) (ht : t ∈ X) : t ≠ i ∧ t ≠ j := by simpa [Z] using hx ht
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < X.card by omega)
  let w := entry q i u - entry q j u
  have he (t) (ht : t ≠ i) (ht' : t ≠ j) : entry q i t - entry q j t = w :=
    diff_const hz hh hN ht ht' (hn u hu).1 (hn u hu).2
  have hl := swap (i := i) (j := j) hz (X := X) (by omega)
    (fun hi => (hn _ hi).1 rfl) (fun hj => (hn _ hj).2 rfl)
  rw [sum_congr rfl (fun t ht => he t (hn t ht).1 (hn t ht).2),sum_const,hw,nsmul_eq_mul] at hl
  exact ⟨w,he,hl⟩
end Binary
end SignMatrixThresholds
