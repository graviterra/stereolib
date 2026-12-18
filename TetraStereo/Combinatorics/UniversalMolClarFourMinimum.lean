import TetraStereo.Combinatorics.UniversalMolClarFourWitness
import TetraStereo.Combinatorics.UniversalMolClarParityDecision

/-! # Exact scalar cost of complex-state identification

One fixed product setting attains the bound. A single normalized
matching mixture witnesses the lower bound simultaneously for every
deterministic decision tree of arbitrary real linear measurements.
-/
namespace TetraStereo.Clar.Four
open Finset Quantum Matching Support Inertia Parity
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {T : Type*}
  {r : ℕ} {A : Ens (Bits I) r}

def observe (c : Chart E) (z : Bits I) : Reading I where
  toFun X := (Quantum.pair X (projection c z)).re
  map_add' X Y := by simp [Quantum.pair,add_mul,sum_add_distrib]
  map_smul' t X := by
    simp [Quantum.pair,←Complex.coe_smul,←mul_sum,mul_assoc]

theorem entry (c : Chart E) (z : Bits I) (A : Ens (Bits I) r) :
    observe c z (gram A) = frequency c A z := by
  change (Quantum.read A (projection c z)).re = _
  rw [frequency_eq,Complex.ofReal_re]

def Complete (E : I → I → Prop) (L : T → Reading I) :=
  ∀ X, Data E X → Resolves E X L

theorem selected (c : Chart E) :
    ∃ S : Finset (Bits I), S.card ≤ Fintype.card (Drawing E)^2 - 1 ∧
      Complete E (fun z : ↥S => observe c z.val) := by
  obtain ⟨S,s,ok⟩ := short c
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

theorem lower [Fintype T] (c : Chart E) {L : T → Reading I} (ok : Complete E L) :
    Fintype.card (Drawing E)^2 - 1 ≤ Fintype.card T := by
  by_cases ne : Nonempty (Drawing E)
  · obtain ⟨w,p,h⟩ := interior c ne
    exact lower_at c p h (ok _ (data w (fun i => (p i).le) h))
  haveI := not_nonempty_iff.mp ne
  simp

theorem minimum (c : Chart E) :
    ∃ S : Finset (Bits I), S.card = Fintype.card (Drawing E)^2 - 1 ∧
      Complete E (fun z : ↥S => observe c z.val) := by
  obtain ⟨S,k,ok⟩ := selected c
  exact ⟨S,le_antisymm k (by simpa only [Fintype.card_coe] using lower c ok),ok⟩

def answers (X : Obs (Bits I)) (L : Reading I) := L X

def distinguishes (E : I → I → Prop) (X : Obs (Bits I)) (P : Plan (Reading I)) :=
  ∀ Y, Data E Y → Plan.record (answers X) P = Plan.record (answers Y) P → X = Y

theorem adaptive (c : Chart E) (ne : Nonempty (Drawing E)) :
    ∃ X, Data E X ∧ ∀ P : Plan (Reading I), distinguishes E X P →
      Fintype.card (Drawing E)^2 - 1 ≤ (Plan.visited (answers X) P).card := by
  obtain ⟨w,p,h⟩ := interior c ne
  refine ⟨cone E w,data w (fun i => (p i).le) h,fun P k => ?_⟩
  let S := Plan.visited (answers (cone E w)) P
  have ok : Resolves E (cone E w) (fun i : ↥S => i.val) := by
    intro Y d hit
    apply k _ d
    exact (Plan.record_iff _ _ _).mpr (fun i hi => hit ⟨i,hi⟩)
  simpa only [Fintype.card_coe] using lower_at c p h ok

assert_kernel_only entry
assert_kernel_only lower
assert_kernel_only minimum
assert_kernel_only adaptive
end
end TetraStereo.Clar.Four
