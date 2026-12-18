import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredRandom

/-! # Arbitrary interleaving, optional stopping, and first-use billing -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {A B : T × V → Bool} {F G : T × V → Z → R} {y : T × V → Z} {pad : Z} {k : ℕ}

/-- Product of partial history masses. It is not conditioned on reaching
the current history, so a zero-probability history needs no special case. -/
def population (P : (V → Z → R) → (V → Z) → ℝ) (pad : Z)
    (A : T × V → Bool) (F : T × V → Z → R) (y : T × V → Z) :=
  ∏ i, ∑ z ∈ Batch.segment pad (lane A i) (lane y i), P (lane F i) z

/-- The two results at a node give its unnormalized acceptance masses
and unnormalized expected numbers of future first touches. Each step
adds precisely the number of copies first measured in that step.
The protocol itself makes no assumption about statistical difficulty. -/
inductive Run (T : Type*) [Fintype T] [DecidableEq T]
    (ok : (V → Z → R) → Prop) (P : Bool → (V → Z → R) → (V → Z) → ℝ) (pad : Z) :
    ℕ → (T × V → Bool) → (T × V → Z → R) → (T × V → Z) → Result → Result → Prop
  | stop {k A F y} (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Run T ok P pad k A F y
        ⟨p*population (P false) pad A F y,0⟩ ⟨p*population (P true) pad A F y,0⟩
  | random {k A F y} {K : Type} [Fintype K] (D : K → ℝ) (p : Distribution D)
      {X Y : K → Result} (next : ∀ z, Run T ok P pad k A F y (X z) (Y z)) :
      Run T ok P pad k A F y (mix D X 0) (mix D Y 0)
  | step {k A F y B G} (grow : Extends A B) (good : parallel T ok G)
      (keep : ∀ i, A i = true → G i = F i) {X Y : (T × V → Z) → Result}
      (next : ∀ z, report pad A z = y → Run T ok P pad k B G z (X z) (Y z)) :
      Run T ok P pad (k+1) A F y
        (bill (Batch.segment pad A y) (touched A B) (population (P false) pad A F y) X)
        (bill (Batch.segment pad A y) (touched A B) (population (P true) pad A F y) Y)

/-- Any finite protocol drawing from the pool T of independent copies.
Each spin is measured at most once. Sites may be left unmeasured. -/
def Test (T : Type*) [Fintype T] [DecidableEq T] (ok : (V → Z → R) → Prop)
    (P : Bool → (V → Z → R) → (V → Z) → ℝ) (x y : Result) :=
  ∃ pad F k, parallel T ok F ∧ Run T ok P pad k (fun _ => false) F (fun _ => pad) x y

end Stored

end
end TetraStereo.Clar.Hidden
