import TetraStereo.KernelOnly
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Lattice

/-!
# When distinct inputs become indistinguishable

This definition uses only a topology of inputs and the equality of
outputs. Under a continuous open first measurement the sources of
local ambiguity in two successive measurements separate exactly.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Measurement
open Set Filter Topology
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

def Branch (f : X → Y) (x : X) := ∀ U ∈ 𝓝 x, ¬ Set.InjOn f U

theorem compose (ct : Continuous f) (op : IsOpenMap f) (g : Y → Z) (x : X) :
    Branch (g ∘ f) x ↔ Branch f x ∨ Branch g (f x) := by
  constructor
  · contrapose!
    rintro ⟨a,b⟩
    simp only [Branch,not_forall,not_not] at a b ⊢
    obtain ⟨U,u,i⟩ := a
    obtain ⟨V,v,j⟩ := b
    exact ⟨U ∩ f ⁻¹' V,inter_mem u (ct.continuousAt v),
      fun _ c _ d e => i c.1 d.1 (j c.2 d.2 e)⟩
  rintro (a|b) U u inj
  · exact a U u fun _ c _ d e => inj c d (congrArg g e)
  apply b (f '' U) (op.image_mem_nhds u)
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ e
  exact congrArg f (inj hc hd e)

def fiber (f : X → Y) (y : Y) := {x | f x = y}

def degree (f : X → Y) (y : Y) := (fiber f y).ncard

def constantPart (f : X → Y) := {y | ∀ᶠ z in 𝓝 y, degree f z = degree f y}

omit [TopologicalSpace X] in
theorem constant_open (f : X → Y) : IsOpen (constantPart f) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  change ∀ᶠ z in 𝓝 y, z ∈ constantPart f
  change ∀ᶠ z in 𝓝 y, degree f z = degree f y at hy
  exact (eventually_eventually_nhds.mpr hy).mono fun z e => by
    change ∀ᶠ w in 𝓝 z, degree f w = degree f z
    rw [e.self_of_nhds]
    exact e

/-- For any system of open neighborhoods of the inputs at y,
every sufficiently nearby fiber meets each neighborhood and has no other
points. The two assertions use openness and closedness respectively. -/
theorem localized (op : IsOpenMap f) (cl : IsClosedMap f) (y : Y)
    (fin : (fiber f y).Finite) (U : X → Set X)
    (around : ∀ x ∈ fiber f y, x ∈ U x ∧ IsOpen (U x)) :
    ∀ᶠ z in 𝓝 y, (∀ p ∈ fiber f z, ∃ x ∈ fiber f y, p ∈ U x) ∧
      ∀ x ∈ fiber f y, (U x ∩ fiber f z).Nonempty := by
  let A := ⋃ x ∈ fiber f y, U x
  have oa : IsOpen A := isOpen_biUnion fun x e => (around x e).2
  have no : y ∉ f '' Aᶜ := by
    rintro ⟨x,ne,hx⟩
    exact ne (Set.mem_iUnion₂.mpr ⟨x,hx,(around x hx).1⟩)
  apply Filter.Eventually.and
  · have safe : ∀ᶠ z in 𝓝 y, z ∉ f '' Aᶜ := (cl _ oa.isClosed_compl).isOpen_compl.mem_nhds no
    apply safe.mono
    intro z ok p e
    have mem : p ∈ A := by_contra fun out => ok ⟨p,out,e⟩
    obtain ⟨x,hx,px⟩ := Set.mem_iUnion₂.mp mem
    exact ⟨x,hx,px⟩
  rw [fin.eventually_all]
  intro x e
  have near : ∀ᶠ z in 𝓝 y, z ∈ f '' U x :=
    (op _ (around x e).2).mem_nhds ⟨x,(around x e).1,e⟩
  exact near.mono fun _ ⟨p,hp,eq⟩ => ⟨p,hp,eq⟩

assert_kernel_only compose
assert_kernel_only constant_open
assert_kernel_only localized

end
end TetraStereo.Combinatorics.RingBoundary.Measurement
