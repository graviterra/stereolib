import TetraStereo.Combinatorics.UniversalRingFlexChords
import TetraStereo.Combinatorics.UniversalRingFlexSeed
import TetraStereo.Combinatorics.UniversalRingReconstructionProfile

/-! # The exact-length observation window

The uncoloured skeleton and the central distance table determine which
queries are available. The hidden marking acts only through the readings.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover
variable {I Y : Type} {bond : I → I → Prop} {p : I → V}

/-- Ambient candidates known from the skeleton and one geometry. -/
def candidates (bond : I → I → Prop) (p : I → V) : Subgroup (Perm I) where
  carrier := {g | (∀ i j, bond (g i) (g j) ↔ bond i j) ∧ Preserved (table p) g}
  one_mem' := ⟨fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  mul_mem' := by
    intro g k a b
    exact ⟨fun i j => (a.1 (k i) (k j)).trans (b.1 i j),
      fun i j => (a.2 (k i) (k j)).trans (b.2 i j)⟩
  inv_mem' := by
    intro g a
    exact ⟨fun i j => by simpa using (a.1 (g⁻¹ i) (g⁻¹ j)).symm,
      fun i j => by simpa using (a.2 (g⁻¹ i) (g⁻¹ j)).symm⟩

def available (bond : I → I → Prop) (p : I → V) (U : Set (I → V)) :=
  table '' {q | q ∈ U ∧ Locked bond p q ∧ Function.Injective q}

theorem copies_locked {q : I → V} {g : Perm I} {U : Set (I → V)}
    (lock : Locked bond p q) (inj : Function.Injective q) (cand : g ∈ candidates bond p)
    (inside : relabel g (table q) ∈ table '' U) :
    relabel g (table q) ∈ available bond p U := by
  obtain ⟨r,ru,e⟩ := inside
  refine ⟨r,⟨ru,?_,?_⟩,e⟩
  · intro i j b
    rw [e]
    exact (lock _ _ ((cand.1 i j).mpr b)).trans (cand.2 i j)
  intro i j same
  have z : ‖q (g i)-q (g j)‖^2 = 0 := by
    change relabel g (table q) (i,j) = 0
    rw [← e]
    simp [table,same]
  exact g.injective (inj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))))

variable [Fintype I] {U : Set (I → V)} {m : Marking I} {read : Table I → Y}

theorem Link.window (L : Link bond) (hn : 5 ≤ Fintype.card I)
    (inj : Function.Injective p) (seed : ∃ i, Bent bond p i)
    (hu : IsOpen U) (hp : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧
      table q ∈ cell (table p) ∧ Function.Injective (tag (table q)) ∧
      ∀ g ∈ candidates bond p, relabel g (table q) ∈ available bond p U := by
  have f : ∃ᶠ q in 𝓝 p, Locked bond p q ∧ Function.Injective q ∧ Function.Injective (tag (table q)) := by
    rw [frequently_iff]
    intro B h
    obtain ⟨V',sub,op,mem⟩ := mem_nhds_iff.mp h
    obtain ⟨q,v,k,iq,_,d⟩ := L.separate inj seed op mem
    exact ⟨q,sub v,k,iq,L.tags (L.rich hn) d⟩
  have stays : ∀ᶠ q in 𝓝 p, q ∈ U := hu.mem_nhds hp
  apply (f.and_eventually (stays.and (nearby_copies hu hp
    ((cell_open (table p)).mem_nhds (center (table p)))))).mono
  rintro q ⟨⟨k,iq,s⟩,u,a⟩
  exact ⟨u,k,iq,(a (Equiv.refl I) (fun _ _ => rfl)).1,s,
    fun g b => copies_locked k iq b (a g b.2).2⟩

theorem Link.fixed_reconstruction (L : Link bond) (hn : 5 ≤ Fintype.card I)
    (inj : Function.Injective p) (seed : ∃ i, Bent bond p i)
    (hu : IsOpen U) (hp : p ∈ U) (faith : Faithful m read)
    (sub : stabilizer m (table p) ≤ candidates bond p) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧
      recover (table q) (cluster read (available bond p U) (table p) (table q)) =
        (stabilizer m (table p) : Set (Perm I)) := by
  apply (L.window hn inj seed hu hp).mono
  rintro q ⟨u,k,iq,n,s,a⟩
  exact ⟨u,k,iq,exact_recovery faith n (tag_free s) (fun g v => a g (sub v))⟩

theorem Link.anonymous (L : Link bond) (hn : 5 ≤ Fintype.card I)
    (inj : Function.Injective p) (seed : ∃ i, Bent bond p i)
    (hu : IsOpen U) (hp : p ∈ U) (faith : Faithful m read)
    (sub : stabilizer m (table p) ≤ candidates bond p) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧
    ∀ (B : Type) (t : B ≃ cluster read (available bond p U) (table p) (table q))
      (R : Records B), (∀ x, x ∈ R.items) →
      (∀ a b c d, R.same a b c d = true ↔
        profile (t a).val (t b).val = profile (t c).val (t d).val) →
      ∃ ok : R.Sound, letI := R.decoded ok; Nonempty (B ≃* stabilizer m (table p)) := by
  apply (L.window hn inj seed hu hp).mono
  rintro q ⟨u,k,iq,n,s,a⟩
  refine ⟨u,k,iq,fun B t R full data => ?_⟩
  exact group_recovered faith n (tag_free s) (fun g v => a g (sub v)) t
    (profiles_observed faith n s t full data)

assert_kernel_only copies_locked
assert_kernel_only Link.window
assert_kernel_only Link.fixed_reconstruction
assert_kernel_only Link.anonymous

end
end TetraStereo.Combinatorics.RingBoundary.Flex
