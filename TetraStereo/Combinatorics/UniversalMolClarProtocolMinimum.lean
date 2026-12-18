import TetraStereo.Combinatorics.UniversalMolClarProtocol
import TetraStereo.Combinatorics.UniversalMolClarFourMinimum

/-! # An optimal panel of probabilities for a complete setting -/
namespace TetraStereo.Clar.Protocol
open Finset Quantum Matching Support Inertia Parity
open Four (Reading Complete small lower)
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {T : Type*}
  {r : ℕ} {A : Ens (Bits I) r}

def observe (c : Scheme E) (z : Bits I) : Reading I where
  toFun X := (Quantum.pair X (projection c z)).re
  map_add' X Y := by simp [Quantum.pair,add_mul,sum_add_distrib]
  map_smul' t X := by
    simp [Quantum.pair,←Complex.coe_smul,←mul_sum,mul_assoc]

theorem entry (c : Scheme E) (z : Bits I) (A : Ens (Bits I) r) :
    observe c z (gram A) = frequency c A z := by
  change (Quantum.read A (projection c z)).re = _
  rw [frequency_eq,Complex.ofReal_re]

theorem selected (c : Scheme E) :
    ∃ S : Finset (Bits I), S.card ≤ Fintype.card (Drawing E)^2 - 1 ∧
      Complete E (fun z : ↥S => observe c z.val) := by
  obtain ⟨S,s,ok⟩ := small (projection c) (separates c)
  refine ⟨S,s,?_⟩
  rintro X ⟨r,A,a,ma,rfl⟩ Y ⟨t,B,b,mb,rfl⟩ h
  obtain ⟨P,rfl⟩ := Product.encode_iff.mp a
  obtain ⟨Q,rfl⟩ := Product.encode_iff.mp b
  have e : gram P = gram Q := by
    apply ok
    · change Quantum.pair (push (Product.code E) _) _ = Quantum.pair (push (Product.code E) _) _
      rw [←state_encode,←state_encode,←Quantum.read,←Quantum.read,read_energy,read_energy,ma,mb]
    intro z hz
    have hit := h ⟨z,hz⟩
    rw [entry,entry] at hit
    change Quantum.pair (push (Product.code E) _) _ = Quantum.pair (push (Product.code E) _) _
    rw [←state_encode,←state_encode,←Quantum.read,←Quantum.read,frequency_eq,frequency_eq,hit]
  rw [state_encode,state_encode,e]

theorem minimum (k : Chart E) (c : Scheme E) :
    ∃ S : Finset (Bits I), S.card = Fintype.card (Drawing E)^2 - 1 ∧
      Complete E (fun z : ↥S => observe c z.val) := by
  obtain ⟨S,m,ok⟩ := selected c
  exact ⟨S,le_antisymm m (by simpa only [Fintype.card_coe] using lower k ok),ok⟩

assert_kernel_only entry
assert_kernel_only minimum
end
end TetraStereo.Clar.Protocol
