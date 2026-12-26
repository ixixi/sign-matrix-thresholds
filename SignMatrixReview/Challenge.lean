module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Harmonic cutoffs and the rank cost of symmetry

Rows and columns are subsets of an N-element set. An invariant integer
matrix is specified by a table of values indexed by the two weights and the
intersection size. The input is always invariant. We ask how much rational
rank an integral lift needs, with and without the same symmetry.
-/

@[expose] public section
namespace SignMatrixReview
open Finset

/-- Integral matrix indexed on both sides by the Boolean lattice. -/
abbrev Mat (N : ℕ) := Matrix (Finset (Fin N)) (Finset (Fin N)) ℤ

/-- Unused triples of weights and intersection size have no effect. -/
abbrev Table := ℕ → ℕ → ℕ → ℤ

/-- The invariant matrix specified by a table. -/
def matrix (N : ℕ) (f : Table) : Mat N :=
  Matrix.of fun X Y => f X.card Y.card (X ∩ Y).card

/-- Simultaneous permutations of the ground set leave the matrix unchanged. -/
def Invariant {N : ℕ} (A : Mat N) : Prop :=
  ∀ (e : Equiv.Perm (Fin N)) X Y, A (X.map e.toEmbedding) (Y.map e.toEmbedding) = A X Y

/-- Width of the feasible interval starting at max(0, a+b−N). -/
def width (N a b : ℕ) := min a b - (a+b-N)

/-- The order-m difference, up to the overall sign (−1)^m, at offset h
from the start of the intersection interval for weights a and b. -/
def difference (N m : ℕ) (f : Table) (a b h : ℕ) : ℤ :=
  ∑ i ∈ range (m+1), (-1)^i * (m.choose i : ℤ) * f a b (a+b-N+(h+i))

/-- d divides all differences on consecutive windows of length m+1. -/
def Common (N m : ℕ) (f : Table) (d : ℤ) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N, ∀ h, h + m ≤ width N a b → d ∣ difference N m f a b h

/-- Signs at every feasible triple. -/
def Signed (N : ℕ) (f : Table) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N, ∀ i ≤ width N a b,
    f a b (a+b-N+i) = 1 ∨ f a b (a+b-N+i) = -1

/-- Sign inputs whose differences have positive gcd 2^m. The last clause
rules out both an empty family and the identically zero family. -/
def Maximal (N m : ℕ) (f : Table) : Prop :=
  Signed N f ∧ Common N m f (2^m) ∧
    ∃ a ≤ N, ∃ b ≤ N, ∃ h, h + m ≤ width N a b ∧ difference N m f a b h ≠ 0

/-- Entrywise congruence, interpreted as equality for d = 0. -/
def Lift {N : ℕ} (d : ℤ) (A Y : Mat N) : Prop :=
  ∀ X Z, d ∣ Y X Z - A X Z

/-- Integral binomial expansion coefficients indexed by degree and both weights. -/
abbrev Coeff (N : ℕ) := ℕ → Matrix (Fin (N+1)) (Fin (N+1)) ℤ

/-- The rational harmonic block of degree j in the scaled weight basis.
It is zero by the empty sum if j exceeds half the ground set size. -/
noncomputable def block {N : ℕ} (C : Coeff N) (j : ℕ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℚ :=
  ∑ i ∈ Ico j (N/2+1), (((i.choose j : ℚ)^2) / (N-2*j).choose (i-j)) •
    Matrix.of (fun a b : Fin (N+1) => (a.val.choose i : ℚ) * C i a b * b.val.choose i)

/-- An invariant lift with a binomial expansion on each pair of weight
layers. Coefficients vanish above the width. All blocks from m on vanish. -/
def Cutoff {N : ℕ} (m : ℕ) (d : ℤ) (A Y : Mat N) : Prop :=
  Invariant A ∧ Lift d A Y ∧ ∃ C : Coeff N,
    ((∀ i a b, (C i a b : ℚ) ≠ 0 →
      (i ≤ a.val ∧ a.val+i ≤ N) ∧ (i ≤ b.val ∧ b.val+i ≤ N)) ∧
     ∀ (a b : Fin (N+1)) (X : {X : Finset (Fin N) // X.card = a.val})
         (Y : {Y : Finset (Fin N) // Y.card = b.val}),
       (A X.val Y.val : ℚ) =
         ∑ i ∈ range (N/2+1), (C i a b : ℚ) * (X.val ∩ Y.val).card.choose i) ∧
    ∀ j, m ≤ j → block C j = 0

/-- Theorem 1.2. Arbitrary integer tables and moduli, including zero. -/
theorem harmonic_cutoff {N m : ℕ} {d : ℤ} {f : Table} :
    Common N m f d ↔ ∃ A, Cutoff m d A (matrix N f) := by
  sorry

/-- Theorem 1.2. Characterization of the extremal signs by all moduli. -/
theorem maximal_iff_cutoff {N m : ℕ} {f : Table} :
    Maximal N m f ↔ Signed N f ∧ ∀ d : ℤ,
      (∃ A, Cutoff m d A (matrix N f)) ↔ d ∣ (2 : ℤ)^m := by
  sorry

/-- Rank over the rationals, even when congruences are taken modulo four. -/
noncomputable def qrank {N : ℕ} (A : Mat N) := (A.map (Int.cast : ℤ → ℚ)).rank

/-- All uniform rank bounds for invariant lifts of the sign inputs. -/
def invBounds (N m : ℕ) : Set ℕ :=
  {r | ∀ f : Table, Maximal N m f →
    ∃ A, Invariant A ∧ Lift 4 A (matrix N f) ∧ qrank A ≤ r}

/-- All uniform rank bounds when the lift can break symmetry. -/
def freeBounds (N m : ℕ) : Set ℕ :=
  {r | ∀ f : Table, Maximal N m f → ∃ A, Lift 4 A (matrix N f) ∧ qrank A ≤ r}

/-- Theorem 1.3. Both order-one minima are full rank. -/
theorem order_one {N : ℕ} (hN : 2 ≤ N) :
    IsLeast (invBounds N 1) (2^N) ∧ IsLeast (freeBounds N 1) (2^N) := by
  sorry

/-- Theorem 1.3. Both exact order-two minima and the parity-dependent cost. -/
theorem order_two {N : ℕ} (hN : 4 ≤ N) :
    let loss := if N%2 = 0 then N/2-1 else 0
    ∃ r s, IsLeast (invBounds N 2) r ∧ IsLeast (freeBounds N 2) s ∧
      r = (N-1)*N+2 ∧ s = (N-1)*N+2-loss ∧ r = s + loss := by
  sorry

/-- Theorem 1.3. A single input works for every admissible order. -/
theorem simultaneous {N : ℕ} (hN : 2 ≤ N) :
    ∃ f : Table, Invariant (matrix N f) ∧
      (∀ m, 0 < m → 2*m ≤ N → Maximal N m f) ∧
      ∀ A, Lift 4 A (matrix N f) →
        (N-1)*N + 2 ≤ qrank A + (if N%2 = 0 then N/2-1 else 0) := by
  sorry

/-- Theorem 1.4. An upper bound for the free minimum and the exact invariant
minimum. One input admits the cutoff yet forces invariant rank at least 242. -/
theorem order_four :
    (∃ s, IsLeast (freeBounds 8 4) s ∧ s ≤ 239 ∧ s + 3 ≤ 242 ∧ IsLeast (invBounds 8 4) 242) ∧
    ∃ f : Table, Maximal 8 4 f ∧ (∃ A, Cutoff 4 4 A (matrix 8 f)) ∧
      ∀ A, Invariant A → Lift 4 A (matrix 8 f) → 242 ≤ qrank A := by
  sorry

/-- Multiplicity of harmonic degree m, used as the numerical rank threshold. -/
def gap (N m : ℕ) := if m = 0 then 1 else N.choose m - N.choose (m-1)

/-- Theorem 1.5. The transition for the composite window length four. -/
theorem cubic_crossing {N : ℕ} (hN : 6 ≤ N) :
    ∃ r s, IsLeast (invBounds N 3) r ∧ IsLeast (freeBounds N 3) s ∧
      (r < gap N 3 ↔ 34 ≤ N) ∧ (s < gap N 3 ↔ 34 ≤ N) ∧
      (gap N 3 < r ↔ N ≤ 33) ∧ (gap N 3 < s ↔ N ≤ 33) := by
  sorry

/-- Theorem 1.5. The bounds coincide for odd N. -/
theorem cubic_bounds {N : ℕ} (hN : 15 ≤ N) :
    let C := (N-1)*N + 2 + gap N 2 * 8
    ∃ r s, IsLeast (invBounds N 3) r ∧ IsLeast (freeBounds N 3) s ∧
      s ≤ r ∧ r ≤ C ∧ C ≤ s + (if N%2 = 0 then 4*N + (N/2-5) else 0) := by
  sorry

/-- Theorem 1.6. Both strict comparisons at all prime window lengths. -/
theorem prime_crossing {N m : ℕ} (hN : 2*m ≤ N) (hp : (m+1).Prime) :
    ∀ B ∈ ({invBounds N m, freeBounds N m} : Set (Set ℕ)), ∃ r, IsLeast B r ∧
      (r < gap N m ↔ 4 ≤ m ∧ 8*m*(N-m+1) < N^2+3*N) ∧
      (gap N m < r ↔ m ≤ 2 ∨ N^2+3*N ≤ 8*m*(N-m+1)) := by
  sorry

/-- Theorem 1.6. The obstruction is one sign input against every lift.
The implication needs no primality assumption. -/
theorem obstruction {N m : ℕ} (hm : 0 < m) (hN : 2*m ≤ N)
    (hx : m ≤ 2 ∨ N^2+3*N ≤ 8*m*(N-m+1)) :
    ∃ f : Table, Maximal N m f ∧ Invariant (matrix N f) ∧
      ∀ A, Lift 4 A (matrix N f) → gap N m < qrank A := by
  sorry

/-- The number of subsets of size strictly less than m. -/
def volume (N m : ℕ) := ∑ i ∈ range m, N.choose i

/-- Theorem 1.7. A uniform obstruction for every order. -/
theorem lower_bound {N m : ℕ} (hm : 0 < m) (hN : 4*m ≤ N) :
    let E := (N-4*m)*N - (if N%2 = 0 then (N-4*m)/2 else 0)
    ∃ f : Table, Maximal N m f ∧
      ∀ A, Lift 4 A (matrix N f) → 4*volume N m + (N-2*m-1) + E ≤ qrank A := by
  sorry

/-- Theorem 1.7. Two-sided uniform estimates for odd prime window lengths. -/
theorem uniform_estimates {N m : ℕ} (hm : 2 ≤ m) (hN : 4*m ≤ N) (hp : (m+1).Prime) :
    let E := (N-4*m)*N - (if N%2 = 0 then (N-4*m)/2 else 0)
    ∃ r s, IsLeast (invBounds N m) r ∧ IsLeast (freeBounds N m) s ∧
      4*volume N m + (N-2*m-1) + E ≤ s ∧
      s ≤ r ∧ r+2 ≤ 4*volume N m + (N-4*m+3)*N ∧
      r ≤ s + 2*N + 2*m - 1 + (if N%2 = 0 then (N-4*m)/2 else 0) := by
  sorry

/-- Theorem 4.3. Precision 2^(k+1), including tables with all differences zero. -/
theorem precision_bound {N m : ℕ} (hm : 2 ≤ m) (hp : (m+1).Prime) (hN : 2*m ≤ N)
    {f : Table} (hs : Signed N f) (hd : Common N m f (2^m)) (k : ℕ) :
    let t := min k (N/2)
    let B := (N-2*t+1)*N.choose t + 2*volume N t +
      4*(∑ i ∈ Ico (t+1) (N/2+1), gap N i * (m-i))
    ∃ A, Invariant A ∧ Lift (2^(k+1)) A (matrix N f) ∧
      qrank A ≤ B ∧ B ≤ 4*volume N m + (N-2*m+1)*N.choose t := by
  sorry

end SignMatrixReview
