import TetraStereo.Combinatorics.UniversalRingFlexWindow

/-!
# Fixed edges on an arbitrary finite network

The observation space uses one configuration for all distances, even when
rings share vertices or edges. A mask records the relabellings which fix
one complete table. No edge independence or regularity is assumed.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

def family (bond : I → I → Prop) (D : Table I) : Set (Table I) :=
  {E | E ∈ cell D ∧ (∃ q : I → V, Function.Injective q ∧ table q = E) ∧
    ∀ i j, bond i j → E (i,j) = D (i,j)}

def mask (E : Table I) : Set (Perm I) := {g | Preserved E g}

theorem center_mem (bond : I → I → Prop) (hp : Function.Injective p) :
    table p ∈ family bond (table p) :=
  ⟨center _,⟨p,hp,rfl⟩,fun _ _ _ => rfl⟩

theorem copy_mem (e : E ∈ family bond (table p)) (ha : a ∈ candidates bond p) :
    relabel a E ∈ family bond (table p) := by
  obtain ⟨near,⟨q,hq,rfl⟩,edges⟩ := e
  exact ⟨(reflects near a).mpr ha.2,⟨q ∘ a,hq.comp a.injective,rfl⟩,
    fun i j h => (edges _ _ ((ha.1 i j).mpr h)).trans (ha.2 i j)⟩

theorem match_iff : relabel a E = relabel b E ↔ a * b⁻¹ ∈ mask E := by
  change _ ↔ Preserved E _
  rw [← relabel_iff,← relabel_mul]
  constructor
  · intro eq
    rw [eq,relabel_mul,mul_inv_cancel]
    rfl
  intro eq
  have u := congrArg (relabel b) eq
  rw [relabel_mul,relabel_mul,inv_mul_cancel,mul_one] at u
  exact u

theorem transfer (sub : mask E ⊆ mask F) (h : relabel a E = relabel b E) :
    relabel a F = relabel b F := match_iff.mpr (sub (match_iff.mp h))

theorem response (faith : Faithful m read) (near : E ∈ cell D) (ha : Preserved D a) :
    read E = read (relabel a E) ↔ ∃ b ∈ stabilizer m D, a * b⁻¹ ∈ mask E := by
  rw [faith]
  constructor
  · rintro ⟨b,h,eq⟩
    exact ⟨b,⟨h,(reflects near b).mp (eq.symm ▸ (reflects near a).mpr ha)⟩,
      match_iff.mp eq.symm⟩
  rintro ⟨b,h,hb⟩
  exact ⟨b,h.1,(match_iff.mpr hb).symm⟩

assert_kernel_only center_mem
assert_kernel_only copy_mem
assert_kernel_only match_iff
assert_kernel_only transfer
assert_kernel_only response

end
end TetraStereo.Combinatorics.RingBoundary.Network
