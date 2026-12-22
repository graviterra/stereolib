import TetraStereo.Gaussian.CentralPartitionRows
import TetraStereo.Gaussian.CentralPartitionIndependent

/-!
# Graviterra — an independent column forces all the coordinate axes

The tuple need only occur once on a given vector. Induct on the
number of inputs required to be zero. At each step central elimination
produces a row equation. Independence forces the original vector into
the vertical fibre. The conclusion is literal membership on each axis,
before taking ranks or an infimum over old relations.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
open scoped Classical
variable {V I : Type} [AddCommGroup V] {D : Old V} {P : Set (I → V)}
  {g : I → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

theorem output_map {F : V →+ V} {s : Finset I} {i : I} {x : V}
    (h : ∀ y ∈ P, F ∘ y ∈ P) (hx : x ∈ output P s i) : F x ∈ output P s i := by
  obtain ⟨w,hw,rfl⟩ := hx
  exact ⟨F ∘ w,⟨h _ hw.1,fun j hj => (congrArg F (hw.2 _ hj)).trans F.map_zero⟩,rfl⟩

theorem output_all {i : I} {x : V} [Fintype I]
    (h : x ∈ output P (Finset.univ.erase i) i) : ColumnInvariant.axis i x ∈ P := by
  obtain ⟨w,hw,e⟩ := h
  have eq : ColumnInvariant.axis i x = w := by
    funext j
    rw [ColumnInvariant.axis_apply]
    by_cases d : j = i
    · rw [if_pos d,d,e]
    rw [if_neg d,hw.2 _ (Finset.mem_erase.mpr ⟨d,Finset.mem_univ j⟩)]
  exact eq.symm ▸ hw.1

/-- The row test for arbitrary columns of additive endomorphisms. -/
def Isolated (D : Old V) (g : I → V →+ V) :=
  ∀ (i : I) (s : Finset I), i ∉ s → ∀ T, Central D T →
    ∀ M : s → V →+ V, (∀ j, Central D (M j)) →
    ∀ x, T (g i x) = ∑ j : s, M j (g j.val x) → T x = 0

variable [Fintype I] [Module ℚ V] (lin : WithLinear D ℚ) (hd : InAmbient H D)
  (split : Events D)
  (keep : ∀ i, ∀ y ∈ P, g i ∘ y ∈ P)
  (hp : D.has P) (inv : ColumnInvariant.Invariant D P)
include lin hd split keep hp inv

theorem Isolated.erase (h : Isolated D g)
    {x : V} (hx : (fun i => g i x) ∈ P) (s : Finset I) (i : I) (hi : i ∉ s) :
    x ∈ output P s i := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    obtain ⟨K,k,c⟩ := split _ (output_old hp s i) (output_inv inv s i)
    have lifts (j : s) : g j.val x ∈ output P (s.erase j.val) j.val :=
      output_map (keep j.val) (ih _ (Finset.erase_ssubset j.property) _ (Finset.notMem_erase _ _))
    obtain ⟨M,m,e⟩ := central_row hd split hp inv k c hx lifts
    have z := h i s hi _ (c.minus lin) M m x e
    have eq : x = K x := sub_eq_zero.mp z
    exact eq.symm ▸ k.into x

theorem Isolated.axes (h : Isolated D g)
    {x : V} (hx : (fun i => g i x) ∈ P) (i : I) :
    ColumnInvariant.axis i x ∈ P :=
  output_all (h.erase lin hd split keep hp inv hx _ i
    (Finset.notMem_erase _ _))

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Isolated.erase
#print axioms Graviterra.CentralPartition.Isolated.axes
