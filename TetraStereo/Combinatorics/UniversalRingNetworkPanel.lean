import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.Order.Preorder.Finite

/-!
# One pose from each minimal attainable stabilizer

A mask need not occur at a generic smooth point. Even at singular centres,
the masks occurring arbitrarily close occur in every sufficiently small
window and no others occur there. This uses finiteness of the sites only.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

variable {X P : Set (Table I)}

/-- P uses genuine members of X. Every table in X has a witness in P
which makes at least as many distinctions between relabellings. -/
def Panel (X P : Set (Table I)) : Prop :=
  P ⊆ X ∧ ∀ F ∈ X, ∃ E ∈ P, mask E ⊆ mask F

def germs (X : Set (Table I)) (D : Table I) : Set (Set (Perm I)) :=
  {S | D ∈ closure {E | E ∈ X ∧ mask E = S}}

theorem Panel.intersection (h : Panel X P) (a : Perm I) :
    (∀ E ∈ P, a ∈ mask E) ↔ ∀ F ∈ X, a ∈ mask F := by
  refine ⟨fun t F f => ?_,fun t E e => t E (h.1 e)⟩
  obtain ⟨E,e,sub⟩ := h.2 F f
  exact sub (t E e)

variable [Fintype I]

theorem finite_panel (X : Set (Table I)) :
    ∃ P : Set (Table I), P.Finite ∧ Panel X P ∧ Set.InjOn mask P ∧
      ∀ E ∈ P, Minimal (· ∈ mask '' X) (mask E) := by
  classical
  let M := {S | Minimal (· ∈ mask '' X) S}
  have pick (s : M) : ∃ E ∈ X, mask E = s.val := s.property.1
  choose q good eq using pick
  have inj (s t : M) (h : mask (q s) = mask (q t)) : s = t :=
    Subtype.ext ((eq s).symm.trans (h.trans (eq t)))
  refine ⟨Set.range q,finite_range q,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact good s
  · intro F f
    let A := {S | S ∈ mask '' X ∧ S ⊆ mask F}
    obtain ⟨S,⟨mem,sub⟩,min⟩ := A.toFinite.exists_minimal
      ⟨mask F,mem_image_of_mem _ f,Subset.rfl⟩
    let s : M := ⟨S,mem,fun _ h le => min ⟨h,le.trans sub⟩ le⟩
    exact ⟨q s,mem_range_self s,by rw [eq]; exact sub⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
    exact congrArg q (inj s t h)
  rintro _ ⟨s,rfl⟩
  rw [eq]
  exact s.property

/-- A single neighborhood works at once for all masks, including those
that only occur on exceptional branches. -/
theorem stable_germs (X : Set (Table I)) (D : Table I) :
    ∃ W ∈ 𝓝 D, ∀ U ∈ 𝓝 D, U ⊆ W → mask '' (X ∩ U) = germs X D := by
  classical
  have event : ∀ᶠ E in 𝓝 D, ∀ S : Set (Perm I), S ∉ germs X D →
      E ∉ {F | F ∈ X ∧ mask F = S} := by
    rw [eventually_all]
    intro S
    by_cases h : S ∈ germs X D
    · exact Eventually.of_forall fun _ u => (u h).elim
    have outside : ∀ᶠ E in 𝓝 D, E ∈ (closure {F | F ∈ X ∧ mask F = S})ᶜ :=
      isClosed_closure.isOpen_compl.mem_nhds h
    exact outside.mono fun _ t _ e => t (subset_closure e)
  obtain ⟨W,w,hw⟩ := eventually_iff_exists_mem.mp event
  refine ⟨W,w,fun U u sub => ?_⟩
  ext S
  constructor
  · rintro ⟨E,⟨e,v⟩,eq⟩
    exact Classical.byContradiction fun no => hw E (sub v) S no ⟨e,eq⟩
  intro h
  obtain ⟨V,vu,op,mem⟩ := mem_nhds_iff.mp u
  obtain ⟨E,v,e,eq⟩ := mem_closure_iff.mp (show D ∈ closure {F | F ∈ X ∧ mask F = S} from h) V op mem
  exact ⟨E,⟨e,vu v⟩,eq⟩

assert_kernel_only Panel.intersection
assert_kernel_only finite_panel
assert_kernel_only stable_germs

end
end TetraStereo.Combinatorics.RingBoundary.Network
