module

public import SignMatrixThresholds.Edges

/-! The binary degree-three space on the middle layer and the three involutions. -/

@[expose] public section
namespace SignMatrixThresholds.Eight
open Binary

abbrev Mid := Layer 8 4

def mono (T : Word 8) (X : Mid) : K := if T ⊆ X.val then 1 else 0

def V : Submodule K (Mid → K) :=
  Submodule.span K {v | ∃ T : Word 8, T.card ≤ 3 ∧ mono T = v}

def tau (i : Fin 3) : Equiv.Perm (Fin 8) :=
  if i = 0 then Equiv.swap 0 1 * Equiv.swap 2 3
  else if i = 1 then Equiv.swap 4 5 * Equiv.swap 6 7
  else Equiv.swap 2 3 * Equiv.swap 4 6 * Equiv.swap 5 7

theorem tau_self : ∀ (i : Fin 3) (a : Fin 8), tau i (tau i a) = a := by decide

def flipMid (i : Fin 3) (X : Mid) : Mid :=
  ⟨X.val.map (tau i).toEmbedding, by rw [Finset.card_map, X.property]⟩

def fixed : Submodule K (Mid → K) where
  carrier := {v | v ∈ V ∧ ∀ i X, v (flipMid i X) = v X}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {_ _} hv hw =>
    ⟨V.add_mem hv.1 hw.1, fun i X => congrArg₂ (· + ·) (hv.2 i X) (hw.2 i X)⟩
  smul_mem' := fun a _ hv =>
    ⟨V.smul_mem a hv.1, fun i X => congrArg (a • ·) (hv.2 i X)⟩

def diffs : Submodule K (Mid → K) :=
  Submodule.span K {w | ∃ (i : Fin 3) (v : Mid → K),
    v ∈ V ∧ (fun X => v (flipMid i X) - v X) = w}

end SignMatrixThresholds.Eight
