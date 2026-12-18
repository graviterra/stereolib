import TetraStereo.Combinatorics.UniversalMolClarTrioTomography
import TetraStereo.Combinatorics.UniversalMolClarProtocolMinimum

/-! # Optimal scalar cost of the tilted three-axis setting -/
namespace TetraStereo.Clar.Trio
open Finset Matching
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

abbrev observe (c : Chart E) := Protocol.observe (scheme c)

theorem minimum (c : Chart E) :
    ∃ S : Finset (Bits I), S.card = Fintype.card (Drawing E)^2 - 1 ∧
      Four.Complete E (fun z : ↥S => observe c z.val) :=
  Protocol.minimum c (scheme c)

assert_kernel_only minimum
end
end TetraStereo.Clar.Trio
