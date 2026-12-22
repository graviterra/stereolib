import TetraStereo.Gaussian.HatArithmeticResidueTest
import TetraStereo.Gaussian.HatArithmeticAllRows

/-!
# Graviterra — counting the factors accepting one test vector

On a product of unary invariant predicates the residue test counts
exactly the coordinates accepting the vector. This detects boundary
membership as well as the location of a cut.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

open Set Function

variable {R V I k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
  (φ : R →+* k) (sur : Surjective φ) (unit : ∀ a, φ a ≠ 0 → IsUnit a)
  (K : I → Set V) (x : V)

def rectangle (K : I → Set V) : Set (I → V) := {y | ∀ i, y i ∈ K i}

open scoped Classical in
def pad (k : Type) [Field k] (K : I → Set V) (x : V) :
    ({i // x ∈ K i} → k) →ₗ[k] (I → k) where
  toFun b i := if h : x ∈ K i then b ⟨i,h⟩ else 0
  map_add' _ _ := by
    funext i
    by_cases h : x ∈ K i <;> simp [h]
  map_smul' _ _ := by
    funext i
    by_cases h : x ∈ K i <;> simp [h]

omit [AddCommGroup V] in
theorem pad_inj : Injective (pad k K x) := by
  intro a b h
  funext i
  simpa only [pad,LinearMap.coe_mk,AddHom.coe_mk,dif_pos i.property] using congrFun h i.val

omit [AddCommGroup V] in
theorem pad_mem (b : I → k) :
    b ∈ LinearMap.range (pad k K x) ↔ ∀ i, x ∉ K i → b i = 0 := by
  constructor
  · rintro ⟨c,rfl⟩ i h
    simp [pad,h]
  intro h
  refine ⟨fun i => b i.val,?_⟩
  funext i
  by_cases e : x ∈ K i
  · simp [pad,e]
  simp [pad,e,h i e]

lemma Part.scale {A : Set V} (h : Part R A) (a : R) {z} (hz : z ∈ A) : a • z ∈ A :=
  h.2 (a • (1 : Module.End R V)) z hz

include sur unit

theorem directions_rectangle (h : ∀ i, Part R (K i)) :
    directions φ (rectangle K) x = (LinearMap.range (pad k K x) : Set (I → k)) := by
  ext b
  change _ ↔ b ∈ LinearMap.range _
  rw [pad_mem]
  constructor
  · rintro ⟨c,hc,rfl⟩ i he
    by_contra no
    obtain ⟨u,hu⟩ := unit (c i) no
    have h' : c i • x ∈ K i := hc i
    have hw := (h i).scale (↑u⁻¹ : R) h'
    rw [← hu,smul_smul,Units.inv_mul,one_smul] at hw
    exact he hw
  intro hb
  classical
  choose a ha using fun i => sur (b i)
  let c := fun i => if x ∈ K i then a i else 0
  refine ⟨c,fun i => ?_,funext fun i => ?_⟩
  · change c i • x ∈ K i
    by_cases e : x ∈ K i
    · exact (h i).scale _ e
    rw [show c i = 0 from if_neg e,zero_smul]
    exact (h i).1
  by_cases e : x ∈ K i
  · exact (congrArg φ (show c i = a i from if_pos e)).trans (ha i)
  exact (congrArg φ (show c i = 0 from if_neg e)).trans ((map_zero φ).trans (hb i e).symm)

theorem score_rectangle [Fintype I] (h : ∀ i, Part R (K i)) :
    score φ (rectangle K) x = Nat.card {i // x ∈ K i} := by
  classical
  rw [score,directions_rectangle φ sur unit K x h,Submodule.span_eq,
    LinearMap.finrank_range_of_inj (pad_inj K x),Module.finrank_pi,Nat.card_eq_fintype_card]

#print axioms pad_inj
#print axioms pad_mem
#print axioms directions_rectangle
#print axioms score_rectangle

end Graviterra.Hat.Arithmetic.Extension
