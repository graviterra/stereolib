import TetraStereo.KernelOnly
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Irreducible

/-!
# Recovering a hidden subgroup on a constrained family

The known action of the ambient group M on all available states X is
fixed. A hidden subgroup H supplies only its coincidence relation.
There is always a largest subgroup with that relation. We test universal
identifiability at the meet-irreducibles of the subgroup lattice.
This tests all subgroups of M, not only those definable by a restricted
class of markings. No finiteness assumption on the state space is needed.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

variable {M X : Type*} [Group M] [MulAction M X]

def coincide (H : Subgroup M) (x y : X) : Prop :=
  ∃ h ∈ H, h • x = y

theorem coincide_equiv (H : Subgroup M) : Equivalence (coincide H (X := X)) where
  refl x := ⟨1,H.one_mem,one_smul _ x⟩
  symm := by
    rintro x _ ⟨h,hh,rfl⟩
    exact ⟨_,H.inv_mem hh,inv_smul_smul h x⟩
  trans := by
    rintro x _ _ ⟨h,hh,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨_,H.mul_mem hk hh,mul_smul k h x⟩

/-- The input relation and the ambient action suffice to define the answer. -/
def detector (M : Type*) [Group M] [MulAction M X]
    (r : X → X → Prop) (hr : Equivalence r) : Subgroup M where
  carrier := {g | ∀ x : X, r x (g • x)}
  one_mem' x := by rw [one_smul]; exact hr.refl x
  mul_mem' := by
    intro g k a b x
    rw [mul_smul]
    exact hr.trans (b x) (a (k • x))
  inv_mem' := by
    intro g a x
    have step := a (g⁻¹ • x)
    rw [smul_inv_smul] at step
    exact hr.symm step

variable (X) in
def envelope (H : Subgroup M) : Subgroup M :=
  detector M (coincide H) (coincide_equiv (X := X) H)

variable {H K : Subgroup M}

theorem mem_envelope (g : M) :
    g ∈ envelope X H ↔ ∀ x : X, coincide H x (g • x) := Iff.rfl

variable (X) in
theorem le_envelope (H : Subgroup M) : H ≤ envelope X H :=
  fun g hg _ => ⟨g,hg,rfl⟩

variable (X) in
theorem envelope_mono (h : H ≤ K) : envelope X H ≤ envelope X K := by
  intro g hg x
  obtain ⟨k,hk,e⟩ := hg x
  exact ⟨k,h hk,e⟩

/-- Membership of a candidate group below the envelope means that
every coincidence it predicts actually occurs. -/
theorem le_iff : K ≤ envelope X H ↔ ∀ x y : X, coincide K x y → coincide H x y := by
  constructor
  · rintro h x _ ⟨g,hg,rfl⟩
    exact h hg x
  exact fun h g hg x => h x (g • x) ⟨g,hg,rfl⟩

theorem envelope_data (H : Subgroup M) :
    coincide (X := X) (envelope X H) = coincide H := by
  funext x y
  apply propext
  refine ⟨le_iff.mp le_rfl x y,?_⟩
  rintro ⟨g,hg,h⟩
  exact ⟨g,le_envelope X H hg,h⟩

theorem same_iff : coincide (X := X) H = coincide K ↔ envelope X H = envelope X K := by
  constructor
  · intro h
    apply Subgroup.ext
    intro g
    rw [mem_envelope,mem_envelope,h]
  exact fun h => (envelope_data H).symm.trans
    ((congrArg (coincide (X := X)) h).trans (envelope_data K))

variable (X) in
theorem envelope_idem (H : Subgroup M) : envelope X (envelope X H) = envelope X H :=
  same_iff.mp (envelope_data H)

/-- Every possible hidden subgroup is uniquely determined. -/
def Identifies (M X : Type*) [Group M] [MulAction M X] : Prop :=
  Function.Injective (coincide (M := M) (X := X))

theorem identifies_all : Identifies M X ↔ ∀ H : Subgroup M, envelope X H = H := by
  constructor
  · exact fun h H => h (envelope_data H)
  intro h H K e
  exact (h H).symm.trans ((same_iff.mp e).trans (h K))

/-- Meet-irreducible subgroups are a complete set of tests. -/
theorem identifies_iff [Finite M] :
    Identifies M X ↔ ∀ H : Subgroup M, InfIrred H → envelope X H = H := by
  apply identifies_all.trans
  refine ⟨fun h H _ => h H,fun h H => le_antisymm ?_ (le_envelope X H)⟩
  obtain ⟨s,e,irred⟩ := exists_infIrred_decomposition H
  refine le_trans ?_ e.le
  apply Finset.le_inf
  intro L hL
  have inc : H ≤ L := e.ge.trans (Finset.inf_le hL)
  exact (envelope_mono X inc).trans (h L (irred hL)).le

omit [MulAction M X] in
/-- For an irreducible target, a single member of any subgroup family
intersecting to the target already suffices, even for infinite X. -/
theorem single_witness [Finite M] (irred : InfIrred H) (test : X → Subgroup M)
    (meet : ∀ g, g ∈ H ↔ ∀ x, g ∈ test x) : ∃ x, test x = H := by
  classical
  letI := Fintype.ofFinite (Subgroup M)
  let tests := Finset.univ.filter fun L => ∃ x, test x = L
  have eq : tests.inf id = H := by
    apply le_antisymm
    · intro g hg
      apply (meet g).mpr
      intro x
      have mem : test x ∈ tests :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩
      exact (Finset.inf_le (f := id) mem : tests.inf id ≤ test x) hg
    apply Finset.le_inf
    intro L hL
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp hL).2
    exact fun g hg => (meet g).mp hg x
  obtain ⟨L,hL,rfl⟩ := irred.finset_inf_eq eq
  exact (Finset.mem_filter.mp hL).2

/-- Use only coincidences on the ambient orbit of a single state.
The product of two admissible permutations must be tested at every translate
of x, since a coincidence at x alone need not be stable under composition. -/
def orbitEnvelope (H : Subgroup M) (x : X) : Subgroup M :=
  detector M (fun a b : M => coincide H (a • x) (b • x))
    ⟨fun a => (coincide_equiv H).refl (a • x),
      fun {_ _} h => (coincide_equiv H).symm h,
      fun {_ _ _} a b => (coincide_equiv H).trans a b⟩

theorem mem_orbitEnvelope (g : M) (x : X) :
    g ∈ orbitEnvelope H x ↔ ∀ a : M, coincide H (a • x) (g • a • x) := by
  change (∀ a : M, coincide H (a • x) ((g * a) • x)) ↔ _
  simp only [mul_smul]

theorem envelope_meet (g : M) :
    g ∈ envelope X H ↔ ∀ x : X, g ∈ orbitEnvelope H x := by
  constructor
  · exact fun hg x => (mem_orbitEnvelope g x).mpr fun a => hg (a • x)
  intro h x
  simpa only [one_smul] using (mem_orbitEnvelope g x).mp (h x) 1

/-- One ambient orbit for each meet-irreducible subgroup suffices.
The orbit may depend on the subgroup under test. -/
theorem one_orbit_iff [Finite M] :
    Identifies M X ↔ ∀ H : Subgroup M, InfIrred H → ∃ x : X, orbitEnvelope H x = H := by
  rw [identifies_iff]
  constructor
  · intro h L irr
    refine single_witness irr (orbitEnvelope L) (fun g => ?_)
    rw [← envelope_meet,h L irr]
  intro h L irr
  obtain ⟨x,eq⟩ := h L irr
  refine le_antisymm (fun g hg => ?_) (le_envelope X L)
  exact eq.le ((envelope_meet g).mp hg x)

assert_kernel_only single_witness
assert_kernel_only mem_orbitEnvelope
assert_kernel_only envelope_meet
assert_kernel_only one_orbit_iff

assert_kernel_only coincide_equiv
assert_kernel_only mem_envelope
assert_kernel_only le_envelope
assert_kernel_only envelope_mono
assert_kernel_only le_iff
assert_kernel_only envelope_data
assert_kernel_only same_iff
assert_kernel_only envelope_idem
assert_kernel_only identifies_all
assert_kernel_only identifies_iff

end TetraStereo.Combinatorics.RingBoundary.Flex
