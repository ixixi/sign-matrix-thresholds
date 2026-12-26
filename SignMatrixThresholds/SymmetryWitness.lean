module

public import SignMatrixThresholds.Interpolation
public import SignMatrixThresholds.Packing

/-! A witness with unit pivots after separate row and column scalings. -/

@[expose] public section
namespace SignMatrixThresholds
open Matrix Finset
variable {N p q n : ℕ}

def splitLength (N p q n : ℕ) : Prop :=
  0 < p ∧ (q = p ∨ q = 2*p) ∧ N = p*q*n ∧ n%2 = 1 ∧ (N = 4 → p = 2 ∧ q = 2)

theorem split_exists (hN : 0 < N) : ∃ p q n, splitLength N p q n := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N = 4
    · subst N
      exact ⟨2,2,1,by unfold splitLength;decide⟩
    by_cases h4 : 4 ∣ N
    · obtain ⟨k,hk⟩ := h4
      obtain ⟨p,q,n,hp,hq,he,hn,_⟩ := ih k (by omega) (by omega)
      refine ⟨2*p,2*q,_,by omega,by omega,?_,hn,by omega⟩
      rw [hk,he]
      ring
    by_cases h2 : 2 ∣ N
    · exact ⟨1,2,N/2,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨1,1,N,by omega,by omega,by omega,by omega,by omega⟩

def numPart (p a : ℕ) := a / a.gcd p
def denPart (p a : ℕ) := p / a.gcd p

theorem parts (hp : 0 < p) (a : ℕ) :
    0 < denPart p a ∧ numPart p a * p = denPart p a * a ∧
    (numPart p a % 2 = 0 → denPart p a % 2 = 1) := by
  have hg := Nat.gcd_pos_of_pos_right a hp
  have hu : numPart p a * a.gcd p = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv : denPart p a * a.gcd p = p := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : Nat.Coprime (numPart p a) (denPart p a) := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hv;omega),?_,?_⟩
  · exact (mul_right_cancel₀ hg.ne' (by
      rw [mul_right_comm,hu,mul_right_comm (denPart _ _),hv,mul_comm]))
  intro he
  by_contra hh
  have hf := Nat.dvd_gcd (by omega : 2 ∣ numPart p a) (by omega : 2 ∣ denPart p a)
  rw [hc.gcd_eq_one] at hf
  omega

theorem balanced_parity (hp : 0 < p) (hq : q = p ∨ q = 2*p) (a : ℕ) :
    (numPart p a % 2 = 0 → denPart p a % 2 = 1 ∧ denPart q a % 2 = 1) ∧
    (numPart p a % 2 = 1 → numPart q a % 2 = 1) := by
  obtain ⟨_,hx,hx'⟩ := parts hp a
  obtain ⟨_,hy,hy'⟩ := parts (show 0 < q by omega) a
  rcases hq with rfl|rfl
  · exact ⟨fun h => ⟨hx' h,hx' h⟩,id⟩
  have he : numPart p a * denPart (2*p) a = 2 * numPart (2*p) a * denPart p a := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_right_comm,hx,mul_right_comm (2*_),
      show 2 * numPart (2*p) a * p = numPart (2*p) a * (2*p) by ring,hy]
    ring
  constructor
  · intro h
    refine ⟨hx' h,?_⟩
    by_contra hn
    have hv : numPart (2*p) a % 2 = 1 := by
      by_contra hh
      exact hn (hy' (by omega))
    have hd : 4 ∣ numPart p a * denPart (2*p) a := Nat.mul_dvd_mul
      (by omega : 2 ∣ numPart p a) (by omega : 2 ∣ denPart (2*p) a)
    rw [he,mul_assoc] at hd
    have hh : numPart (2*p) a * denPart p a % 2 = 1 := by rw [Nat.mul_mod,hv,hx' h]
    omega
  intro h
  by_contra hn
  have hd : numPart p a * denPart (2*p) a % 2 = 1 := by
    rw [Nat.mul_mod,h,hy' (by omega)]
  rw [he,mul_assoc] at hd
  omega

def intercept (p a b : ℕ) : ℕ :=
  if a=b ∧ 0<a ∧ numPart p a % 2 = 0 then 1 else 0

def slope (N a b : ℕ) : ℕ :=
  if N = 4 ∧ a = 1 ∧ b = 1 then 0
  else if N = 4 ∧ ((a=1 ∧ b=2) ∨ (a=2 ∧ b=1)) then 1
  else if a=b ∧ 0<a ∧ a<N then 1 else 0

def symmetryTable (N p : ℕ) : Table := fun a b u =>
  (-1)^(intercept p a b + slope N a b * u)

theorem symmetry_maximal (hN : 4 ≤ N) (p : ℕ) : Maximal N 2 (symmetryTable N p) := by
  have hs : Signed N (symmetryTable N p) := fun _ _ _ _ _ _ => neg_one_pow_eq_or _ _
  have hd : Divisible N 2 (symmetryTable N p) := by
    intro a ha b hb
    apply windows_of_pattern (hs _ ha _ hb) (by omega)
      (s := (-1)^slope N a b) (neg_one_pow_eq_or _ _)
    intro i _
    simp only [line,symmetryTable,add_zero,mul_add,pow_add,pow_mul]
    ring
  have hb : base N 2 2 = 0 := by unfold base;omega
  refine ⟨hs,hd,2,by omega,2,by omega,0,by simp [width,hb],?_⟩
  have h : slope N 2 2 = 1 := by simp [slope,show 2<N by omega]
  have ht : Signs 2 (fun i => line N (symmetryTable N p) 2 2 (0+i)) := by
    intro i hi
    exact hs _ (by omega) _ (by omega) _ (by simp [width,hb,hi])
  have hh := (difference_bound ht).2.mpr (by
    intro i _
    simp [line,hb,symmetryTable,h,pow_add,mul_comm])
  intro hz
  rw [hz] at hh
  norm_num at hh

theorem signed_congruence (a : ℕ) : (4 : ℤ) ∣ (-1)^a - (1-2*(a:ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Nat.cast_succ]
    omega

def levelP (N p : ℕ) : ZSquare N := of fun a b => 1-2*(intercept p a b : ℤ)
def levelQ (N : ℕ) : ZSquare N := of fun a b => -2*(slope N a b : ℤ)

theorem symmetry_residue {A : Mat N} (h : Matches 2 A (matrix N (symmetryTable N p))) :
    AffineResidue 4 A (levelP N p) (levelQ N) := by
  constructor
  · intro a b h
    simp only [levelQ,of_apply,slope] at h
    unfold onLayer
    split_ifs at h <;> omega
  intro X Z
  have hh := signed_congruence (intercept p X.card Z.card + slope N X.card Z.card * (X ∩ Z).card)
  convert dvd_sub hh (h X Z) using 1
  simp only [levelP,levelQ,wt,matrix,of_apply,symmetryTable,Nat.cast_add,Nat.cast_mul]
  ring

end SignMatrixThresholds
