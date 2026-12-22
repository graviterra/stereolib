import TetraStereo.Gaussian.ScalarSingleLimits

/-!
# Graviterra — one common linear map implements all matched predicates

The two models use a single added graph interpreted differently on each
side. The lifting theorem now realizes the entire completed correspondence
by one linear equivalence, with no commutation hypothesis on the graphs.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness Cardinal
open scoped Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} (T : Ranks H) (h : Match H D X Y)

def basis : Basis S where
  test P := Limits H D X Y (one P)
  unary hp b := read_unary H (hp.has b)
  rank := by
    intro P hp b c
    have he := hp.rank T h
    rw [T.one (hp.has false),T.one (hp.has true)] at he
    cases b <;> cases c
    · rfl
    · exact he
    · exact he.symm
    rfl
  full := Formula.limits h (Formula.fixed D.full)
  conj hp hq := hp.conj T h hq

def pairs : System S where
  basis := basis T h
  term := Limits H D X Y
  full := Formula.limits h (Formula.fixed D.full)
  conj hp hq := hp.conj T h hq
  pull f := fun hp => hp.sub T h (some ∘ f)
  drop hp := hp.drop T h
  direction hp := hp.direction T h
  label hp b := H.label (hp.has b)
  zero hp b := H.zero (hp.has b)
  diff hp b := H.diff (hp.has b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := hp.has b
    simpa only [zero_sub,sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

theorem linear (l : WithLinear D K) : Linear (pairs T h) K :=
  ⟨fun a => Formula.limits h (Formula.fixed (l.scalar a)),
    Formula.limits h (Formula.fixed l.sum)⟩

def Implements (H : Ambient S) (D : Old V) (X Y : V →+ V) (g : V ≃ₗ[K] V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Pair V I}, Limits H D X Y P →
    ∀ u, u ∈ P false ↔ g ∘ u ∈ P true

include T h in
theorem implement (l : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, Implements K H D X Y g :=
  ScalarPairs.implement (pairs T h) K (linear T h K l) hκ size

variable {K} {g : V ≃ₗ[K] V} [Fintype I] {P : Pair V I}

theorem Implements.setwise (hg : Implements K H D X Y g) (hp : Limits H D X Y P) :
    (fun v => g ∘ v) '' P false = P true := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hg hp v).mp hv
  intro hu
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  exact ⟨_,(hg hp _).mpr (e.symm ▸ hu),e⟩

include h in
theorem Implements.maps (hg : Implements K H D X Y g) (x : V) : g (X x) = Y (g x) :=
  ((hg (Formula.limits h (Formula.graph D X Y)) (ScalarLift.pair x (X x))).mp rfl).symm

include h in
theorem Implements.fixed (hg : Implements K H D X Y g) {P : Set (I → V)} (hp : D.has P) :
    ∀ u, u ∈ P ↔ g ∘ u ∈ P := hg (Formula.limits h (Formula.fixed hp))

#print axioms pairs
#print axioms implement
#print axioms Implements.setwise
#print axioms Implements.maps
#print axioms Implements.fixed

end Graviterra.ScalarSingle
end
