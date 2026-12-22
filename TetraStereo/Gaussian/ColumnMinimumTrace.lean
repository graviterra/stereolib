import TetraStereo.Gaussian.ColumnInvariantRank
import TetraStereo.Gaussian.ColumnMinimumLattice
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.HatFunctions
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Graviterra — recover scalar coordinates of a stable arithmetic label

A scalar tuple belongs to the coefficient space of a label if its
column at every vector belongs to that label. Free coordinates of an
endomorphism-stable label remain free on the coefficient space.
Consequently the real arithmetic rank equals the ordinary dimension.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Function Set Hat ColumnInvariant
variable {S : Hat.System} {I E : Type} [Field E] {P Q : Set (I → Space S)}
  {s : Finset I} {f : E →+* AddMonoid.End (Space S)}

def trace (f : E →+* AddMonoid.End (Space S)) (hp : Named P) : Submodule E (I → E) where
  carrier := {a | ∀ v, (fun i => f (a i) v) ∈ P}
  zero_mem' := by
    intro v
    simpa only [Pi.zero_apply,map_zero,AddMonoidHom.zero_apply] using zero hp
  add_mem' := by
    intro a b ha hb v
    simp only [Pi.add_apply,map_add]
    exact add hp (ha v) (hb v)
  smul_mem' := by
    intro a b hb v
    convert hb (f a v) using 1
    funext i
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,map_mul]
    rfl

theorem trace_test (hp : Named P) (st : Stable f P)
    (g : Space S →+ E) (eg : ∀ a x, g (f a x) = a * g x) {v} (hv : v ∈ P) :
    (g ∘ v) ∈ trace f hp := by
  intro w
  let L : E →+ Space S :=
    { toFun := fun t => f t w
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  apply st (L.comp g) _ _ hv
  intro a x
  change f (g (f a x)) w = f a (f (g x) w)
  rw [eg,map_mul]
  rfl

theorem trace_injective (hp : Named P) (f : E →+* AddMonoid.End (Space S))
    (fr : Free P s) {a : I → E} (ha : a ∈ trace f hp) (h : ∀ j : s, a j.val = 0) :
    a = 0 := by
  letI := space_nontrivial S
  obtain ⟨z,hz⟩ := exists_ne (0 : Space S)
  have d := fr.det _ (ha z) (funext fun j => by
    change f (a j.val) z = 0
    rw [h j,map_zero]
    rfl)
  funext i
  by_contra ne
  exact hz (injective_at f ne ((congrFun d i).trans (f _).map_zero.symm))

theorem trace_onto (hp : Named P) (st : Stable f P) (fr : Free P s) (b : s → E) :
    ∃ a ∈ trace f hp, ∀ j : s, a j.val = b j := by
  letI := space_nontrivial S
  letI : Module E (Space S) := Module.compHom _ f
  obtain ⟨z,hz⟩ := exists_ne (0 : Space S)
  have nz : z ∉ (⊥ : Submodule E (Space S)) := hz
  obtain ⟨g,_,hg⟩ := (0 : (⊥ : Submodule E (Space S)) →ₗ[E] E).exists_extend_of_notMem nz 1
  obtain ⟨v,hv,e⟩ := fr.onto (fun j => f (b j) z)
  have eq (a : E) (x : Space S) : g (f a x) = a * g x := g.map_smul a x
  refine ⟨_,trace_test hp st g.toAddMonoidHom eq hv,?_⟩
  intro j
  change g (v j.val) = b j
  rw [show v j.val = f (b j) z from congrFun e j,eq,hg,mul_one]

theorem trace_dim (hp : Named P) (st : Stable f P) (fr : Free P s) :
    Module.finrank E (trace f hp) = Fintype.card s := by
  let L : trace f hp →ₗ[E] (s → E) := {
    toFun := fun a j => a.val j.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have b : Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact sub_eq_zero.mp (trace_injective hp f fr ((trace f hp).sub_mem x.property y.property)
        (fun j => sub_eq_zero.mpr (congrFun h j)))
    intro b
    obtain ⟨a,ha,e⟩ := trace_onto hp st fr b
    exact ⟨⟨a,ha⟩,funext e⟩
  exact (LinearEquiv.ofBijective L b).finrank_eq.trans (Module.finrank_pi E)

theorem trace_rank [Fintype I] (hp : Named P) (st : Stable f P) :
    rank P = (Module.finrank E (trace f hp) : ℝ) := by
  obtain ⟨s,fr⟩ := st.free (H := ambient S) hp
  rw [trace_dim hp st fr]
  exact fr.rank (ranks S) hp

theorem trace_inf [Fintype I] (hp : Named P) (hq : Named Q) (f : E →+* AddMonoid.End (Space S)) :
    trace f (cap hp hq) = trace f hp ⊓ trace f hq := by
  ext a
  exact ⟨fun h => ⟨fun x => (h x).1,fun x => (h x).2⟩,fun h x => ⟨h.1 x,h.2 x⟩⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.trace_test
#print axioms Graviterra.ColumnMinimum.trace_onto
#print axioms Graviterra.ColumnMinimum.trace_dim
#print axioms Graviterra.ColumnMinimum.trace_rank
#print axioms Graviterra.ColumnMinimum.trace_inf
