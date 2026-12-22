import TetraStereo.Gaussian.ScalarColumnFailure

/-!
# Graviterra — one-step comparisons and arbitrarily long columns are equivalent

These arguments have no shear or field-action hypotheses. They hold for
any arithmetic operator preserving a closed rational diagram. The desired
column inequality at an unbounded set of lengths forces it at every length.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
include hd cl

theorem vertical (a : Admissible D X) : Vertical D X := by
  intro I J _ _ P hp i o
  obtain ⟨Z,hz,h⟩ := kernel_formula i o hd cl hp
  rw [h X a]
  let W := restrictInput P i Z
  have hw : (ambient S).alg.has W := hd (restrict_has i hp hz)
  have f := select_has (ambient S).alg i
  have le : rank (select i '' W) ≤ rank Z :=
    mono (ranks S) (image_has f hw) (hd hz) (image_subset_iff.mpr (fun _ hx => hx.2))
  have eq : rank W = rank (select i '' W) + rank (part (select i) W) := nullity (ranks S) f hw
  have m : rank (part (select i) W) ≤ rank (part (select i) P) :=
    mono (ranks S) (part_has f hw) (part_has f (hd hp)) (fun _ hv => ⟨hv.1.1,hv.2⟩)
  exact sub_le_iff_le_add'.mpr (eq.trans_le (add_le_add le m))

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include l hx keep

theorem unbounded_iff : (∀ N, ∃ n ≥ N, Density D X n) ↔ Avoids D X := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨N,f⟩ := eventually_fails hd l hx keep hn
    obtain ⟨n,le,d⟩ := h N
    exact f n le d
  intro a N
  exact ⟨N,le_rfl,density hd hx (vertical hd cl ⟨hx,keep,a⟩) N⟩

theorem all_iff : (∀ n, Density D X n) ↔ Avoids D X :=
  ⟨fun h => (unbounded_iff hd cl l hx keep).mp (fun n => ⟨n,le_rfl,h n⟩),
    fun a => density hd hx (vertical hd cl ⟨hx,keep,a⟩)⟩

theorem vertical_iff : Vertical D X ↔ Avoids D X :=
  ⟨fun h => (all_iff hd cl l hx keep).mp (density hd hx h),
    fun a => vertical hd cl ⟨hx,keep,a⟩⟩

#print axioms vertical
#print axioms unbounded_iff
#print axioms all_iff
#print axioms vertical_iff

end Graviterra.ScalarIteration
end
