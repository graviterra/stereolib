import TetraStereo.Gaussian.ScalarPairedLimits

/-!
# Graviterra — implementing the completed joint diagram

The same rational linear isomorphism exchanges every pair of limits,
including tests with both operators as parameters. Passing to two
copies produces an involution that still exchanges all the pairs.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable ScalarExchange
open Cardinal
open scoped Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}
  (T : Ranks H) (h : Facts H D F)

def basis : Basis S where
  test P := Limits H D F (one P)
  unary hp b := read_unary H (hp.has b)
  rank := by
    intro P hp b c
    have he := hp.rank T h b c
    rw [T.one (hp.has b),T.one (hp.has c)] at he
    exact he
  full := basic h (old D F D.full)
  conj hp hq := hp.conj T h hq

def pairs : System S where
  basis := basis T h
  term := Limits H D F
  full := basic h (old D F D.full)
  conj hp hq := hp.conj T h hq
  pull f := Limits.pull T h f
  drop hp := hp.drop T h
  direction hp := hp.direction T h
  label hp b := H.label (hp.has b)
  zero hp b := H.zero (hp.has b)
  diff hp b := H.diff (hp.has b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := hp.has b
    simpa only [zero_sub, sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

theorem linear (l : WithLinear D K) : Linear (pairs T h) K :=
  ⟨fun a => basic h (old D F (l.scalar a)),basic h (old D F l.sum)⟩

def Implements (H : Ambient S) (D : Old V) (F : Bool → V → V) (g : V ≃ₗ[K] V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Pair V I}, Limits H D F P →
    ∀ u, u ∈ P false ↔ g ∘ u ∈ P true

include T h in
theorem implement (l : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, Implements K H D F g :=
  ScalarPairs.implement (pairs T h) K (linear T h K l) hκ size

variable {K} {g : V ≃ₗ[K] V} [Fintype I] {P : Pair V I}

theorem Implements.doubled (hg : Implements K H D F g) (hp : Limits H D F P)
    (u : I → V × V) : onBoth (P false) u ↔ onBoth (P true) (swapWith g ∘ u) := by
  have right := hg hp (Prod.fst ∘ u)
  have left : g.symm ∘ (Prod.snd ∘ u) ∈ P true ↔ Prod.snd ∘ u ∈ P false := by
    have hs : g ∘ (g.symm ∘ (Prod.snd ∘ u)) = Prod.snd ∘ u :=
      funext fun _ => g.apply_symm_apply _
    have e := hg hp.turn (g.symm ∘ (Prod.snd ∘ u))
    rw [hs] at e
    exact e
  exact ⟨fun h => ⟨left.mpr h.2,right.mp h.1⟩,fun h => ⟨right.mpr h.2,left.mp h.1⟩⟩

theorem Implements.setwise (hg : Implements K H D F g) (hp : Limits H D F P) (b : Bool) :
    (fun v => g ∘ v) '' P b = P (!b) := by
  have h (v) : v ∈ P b ↔ g ∘ v ∈ P (!b) := by
    cases b
    · exact hg hp v
    exact hg hp.turn v
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (h v).mp hv
  intro hu
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  exact ⟨_,(h _).mpr (e.symm ▸ hu),e⟩

#print axioms pairs
#print axioms implement
#print axioms Implements.doubled
#print axioms Implements.setwise

end Graviterra.ScalarJoint
end
