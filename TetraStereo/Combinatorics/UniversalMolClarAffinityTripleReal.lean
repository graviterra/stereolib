import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleAligned

/-! # A causal four-round scheme using only real projective axes -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def Scheme.Reality {V : Type*} {m : ℕ} (s : Scheme V m) :=
  ∀ z i a b, conj (s.setting z i a b) = s.setting z i a b

def fourLayers : Site → Fin 4 := Sum.elim ![0,0,1] ![1,3,2]

def circuit (E X : Axis) (M : Bool → Bool → Axis) (R : Prefix → Axis)
    (S : Prefix → Bool → Axis) : Scheme Site 4 :=
  ⟨fourLayers,fun z i b => embed
    ((Sum.elim ![E,X,M (z s₀) (z s₂)]
      ![M (z s₀) (z s₂),S (history z) (z s₅),R (history z)]) i b)⟩

theorem circuit_valid (E X : Axis) (M : Bool → Bool → Axis) (R : Prefix → Axis)
    (S : Prefix → Bool → Axis)
    (he : Ortho E) (hx : Ortho X) (hm : ∀ i j, Ortho (M i j))
    (hr : ∀ p, Ortho (R p)) (hs : ∀ p r, Ortho (S p r)) :
    (circuit E X M R S).Valid := by
  constructor
  · intro z i
    rcases each i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact he.frame
    · exact (hm (z s₀) (z s₂)).frame
    · exact hx.frame
    · exact (hs (history z) (z s₅)).frame
    · exact (hm (z s₀) (z s₂)).frame
    exact (hr (history z)).frame
  intro z w i h
  have second (e : 1 ≤ (fourLayers i).val) : M (z s₀) (z s₂) = M (w s₀) (w s₂) :=
    congrArg₂ M (h s₀ (show 0 < (fourLayers i).val from e))
      (h s₂ (show 0 < (fourLayers i).val from e))
  have third (e : 2 ≤ (fourLayers i).val) : history z = history w := by
    have a := h s₀ (show 0 < (fourLayers i).val by omega)
    have b := h s₂ (show 0 < (fourLayers i).val by omega)
    have c := h s₁ (show 1 < (fourLayers i).val from e)
    have d := h s₄ (show 1 < (fourLayers i).val from e)
    simp only [history,a,b,c,d]
  let liftAxis (q : Axis) (b) := embed (q b)
  rcases each i with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact congrArg liftAxis (second (by decide))
  · rfl
  · exact congrArg liftAxis (congrArg₂ S (third (by decide)) (h s₅ (by change fourLayers s₅ < fourLayers s₃; decide)))
  · exact congrArg liftAxis (second (by decide))
  exact congrArg liftAxis (congrArg R (third (by decide)))

def realCircuit := circuit zAxis xAxis (fun i j => split (zAxis i) (xAxis j))
  Prefix.finish Prefix.align

theorem realCircuit_valid : realCircuit.Valid :=
  circuit_valid _ _ _ _ _ zOrtho xOrtho (fun _ _ => split_ortho _ _)
    Prefix.finish_ortho Prefix.align_ortho

theorem realCircuit_reality : realCircuit.Reality := by
  have e (u : Spin) (b) : conj (embed u b) = embed u b := by cases b <;> simp [embed]
  exact fun _ _ _ _ => e _ _

assert_kernel_only realCircuit_valid
assert_kernel_only realCircuit_reality

end
end TetraStereo.Clar.Affinity.Triple
