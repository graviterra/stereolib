import TetraStereo.Combinatorics.UniversalMolClarTrioGate
import TetraStereo.Combinatorics.UniversalMolClarProtocol

/-! # Tomography in the tilted three-axis setting -/
namespace TetraStereo.Clar.Trio
open Finset Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def scheme (c : Chart E) : Protocol.Scheme E :=
  ⟨setting c,edge c,prefactor c,prefactor_ne c,physical_basis c,bond_outcome c,fun _ => full c⟩

abbrev projection (c : Chart E) := Protocol.projection (scheme c)
abbrev frequency (c : Chart E) (A : Ens (Bits I) r) := Protocol.frequency (scheme c) A

theorem separates (c : Chart E) (x : Four.Pair E → ℂ)
    (zero : ∀ z, Protocol.test (scheme c) z x = 0) : x = 0 :=
  Protocol.separates _ x zero

theorem tomography (c : Chart E) (a : Drawn E A) (b : Drawn E B) :
    frequency c A = frequency c B ↔ gram A = gram B :=
  Protocol.tomography _ a b

theorem singlets [DecidableEq I] (c : Chart E) (a : Drawn E A) (b : TotalSinglet B)
    (z : SameZ A B) (eq : frequency c A = frequency c B) : gram A = gram B :=
  Protocol.singlets c (scheme c) a b z eq

theorem unrestricted [DecidableEq I] (c : Chart E) (a : Drawn E A)
    (z : SameZ A B) (x : SameX A B) (eq : frequency c A = frequency c B) :
    gram A = gram B := Protocol.unrestricted c (scheme c) a z x eq

assert_kernel_only separates
assert_kernel_only tomography
assert_kernel_only singlets
assert_kernel_only unrestricted
end
end TetraStereo.Clar.Trio
