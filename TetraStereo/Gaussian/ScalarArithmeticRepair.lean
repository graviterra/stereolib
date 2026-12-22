import TetraStereo.Gaussian.ScalarArithmeticTransport
import TetraStereo.Gaussian.ScalarImplications

/-!
# Graviterra — lifting a change of diagram while keeping the mark

An arithmetic change of coordinates may move the distinguished
operator. If it is admissible on both arithmetic closures, there is
a rational linear change acting identically on the predicates to the
first change, commuting with the mark and the entire arithmetic center.
The new change of coordinates need not be arithmetic.
-/

noncomputable section
namespace Graviterra.ArithmeticClosure

open Function Set Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D E : Old (Space S)}
  {T : Space S ≃+ Space S} {X : Space S →+ Space S}

structure Match (D : Old (Space S)) (T : Space S ≃+ Space S) (X : Space S →+ Space S)
    (g : Space S ≃+ Space S) : Prop where
  mark : ∀ x, g (X x) = X (g x)
  predicates : ∀ {K : Type} [Fintype K] {Q : Set (K → Space S)}, (hull D).has Q →
    ∀ v, v ∈ Q ↔ g ∘ v ∈ Retag.pull T.symm Q

variable {g : Space S ≃+ Space S}

theorem Match.central (h : Match D T X g)
    (t : (ambient S).alg.has (ScalarTerms.graph T))
    {Z : Space S → Space S} (hz : Central (ambient S) Z) (x : Space S) :
    g (Z x) = Z (g x) := by
  have a := (h.predicates (center D hz) (ScalarLift.pair x (Z x))).mp rfl
  change Z (T.symm (g x)) = T.symm (g (Z x)) at a
  rw [← T.apply_symm_apply (g (Z x)),← a,← hz.2 T t,T.apply_symm_apply]

theorem Match.image (h : Match D T X g) {J : Type} [Fintype J] {P : Set (J → Space S)}
    (hp : (hull D).has P) :
    (fun v => g ∘ v) '' P = Retag.pull T.symm P := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (h.predicates hp v).mp hv
  intro v hv
  have e : g ∘ (g.symm ∘ v) = v := funext fun _ => g.apply_symm_apply _
  exact ⟨g.symm ∘ v,(h.predicates hp _).mpr (e.symm ▸ hv),e⟩

theorem repair [Module ℚ (Space S)] (e : send T D E)
    (t : (ambient S).alg.has (ScalarTerms.graph T))
    (b : (ambient S).alg.has (ScalarTerms.graph T.symm))
    (a : Admissible (hull D) X) (z : Admissible (hull E) X) :
    ∃ g, Match D T X g := by
  have y := back_admissible (natural e t b) t z
  obtain ⟨j,eq,h⟩ := (same_iff_admissible (inside D) (linear D) (closed D) a y.graph).mpr y
  let g := j.toAddEquiv.trans T
  refine ⟨g,?_,?_⟩
  · intro x
    exact (congrArg T (eq x)).trans (back_apply T X (j x))
  intro K _ P hp v
  exact (h hp v).trans (mem (T := T) (v := j ∘ v)).symm

theorem repair_selection {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
    {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (Gaussian.V I u hu)]
    {D E : Old (Gaussian.V I u hu)}
    {T : Gaussian.V I u hu ≃+ Gaussian.V I u hu}
    (d : Gaussian.Selection D) (f : Gaussian.Selection E)
    (e : send T D E)
    (t : (ambient (Gaussian.model I u hu)).alg.has (ScalarTerms.graph T))
    (b : (ambient (Gaussian.model I u hu)).alg.has (ScalarTerms.graph T.symm)) :
    ∃ g, Match D T (Shear.shear I u hu) g := by
  apply repair e t b
  · simpa only [Cubic.orbit,pow_zero,pow_one] using admissible d.experiment_sub
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible f.experiment_sub

#print axioms Match.central
#print axioms Match.image
#print axioms repair
#print axioms repair_selection

end Graviterra.ArithmeticClosure
end
