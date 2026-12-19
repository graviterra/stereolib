import TetraStereo.Combinatorics.UniversalRingBoundaryLocalDegree
import TetraStereo.Combinatorics.UniversalRingBoundaryBridge

/-!
# A counting law in the realized measurement space

The label count, local degree and smallest recurring symmetry order
multiply to the order of the allowed permutation group. The local degree
alone detects the relative frontier. The family S may be arbitrary.
Its saturation is precisely the preimage of its measurement range.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Set Topology HexagonStrip
noncomputable section

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I)
    (S : Set (Table I)) [TopologicalSpace Y] {read : Table I → Y}

/-- Independent of the coordinates chosen for a continuous closed
sensor that separates exactly the allowed relabelling orbits. -/
theorem reconstruction (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (D : S) :
    let A := saturation read S
    let x : A := ⟨D.val,D.val,D.property,rfl⟩
    ∃ a k : ℕ, 0 < a ∧
      (∀ᶠ E in 𝓝 x, a ≤ (fixes m A E).card) ∧
      (∃ᶠ E in 𝓝 x, (fixes m A E).card = a) ∧
      LocalDegree read A x k ∧
      k * a = (fixes m S D).card ∧
      labelCount read (read D.val) * k * a = (groupList m).card ∧
      (onBoundary read (read '' S) (read D.val) ↔ 1 < k) := by
  intro A x
  obtain ⟨a,k,pos,low,recurs,eq,localDeg,em⟩ :=
    constrained_degree m A h (saturation_stable m S h) x
  have same : fixes m A x = fixes m S D := by
    ext g
    rw [mem_fixes,mem_fixes]
  rw [same] at eq
  refine ⟨a,k,pos,low,recurs,localDeg,eq,?_,(unlabelled_iff m S h ct cl D).trans em⟩
  rw [mul_assoc,eq,label_formula m S h D]

/-- The actual finite sensor realizes the law without sensor hypotheses. -/
theorem ring_law (D : S) :
    let r := sensor m
    let A := saturation r S
    let x : A := ⟨D.val,D.val,D.property,rfl⟩
    ∃ a k : ℕ, 0 < a ∧
      (∀ᶠ E in 𝓝 x, a ≤ (fixes m A E).card) ∧
      (∃ᶠ E in 𝓝 x, (fixes m A E).card = a) ∧
      LocalDegree r A x k ∧ k * a = (fixes m S D).card ∧
      labelCount r (r D.val) * k * a = (groupList m).card ∧
      (onBoundary r (r '' S) (r D.val) ↔ 1 < k) :=
  reconstruction m S (sized_faithful (Probes.faithful m))
    (sized_cont (Probes.continuous_read m)) (sized_closed (Probes.continuous_read m)) D

/-- For open placement windows the degree already equals the full
stabilizer order, even when only the specified labels are admitted. -/
theorem open_law {U : Set (I → V)} (hn : 3 ≤ Fintype.card I) (hu : IsOpen U)
    {p : I → V} (hp : p ∈ U) :
    let r := sensor m
    let D : table '' U := ⟨table p,p,hp,rfl⟩
    LocalDegree r (table '' U) D (hits m U p) ∧
      labelCount r (r D.val) * hits m U p = (groupList m).card ∧
      (onBoundary r (r '' (table '' U)) (r D.val) ↔ Symmetric m D.val) := by
  intro r D
  have h : Faithful m r := sized_faithful (Probes.faithful m)
  refine ⟨peak_equals_hits m h hn hu hp,?_,?_⟩
  · rw [hits_count m hu hp]
    exact label_formula m _ h D
  have ct := sized_cont (Probes.continuous_read m)
  have cl := sized_closed (Probes.continuous_read m)
  rw [unlabelled_iff m _ h ct cl D]
  constructor
  · exact emerges_symmetric m _ _
  intro sym
  obtain ⟨g,ag,pr,near⟩ := (emerges_in_window m U hn hu D).mpr sym
  refine ⟨g,ag,pr,?_⟩
  let inc : table '' U → saturation r (table '' U) :=
    fun E => ⟨E.val,E.val,E.property,rfl⟩
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  exact closure_mono (Set.image_subset_iff.mpr (fun _ e => e))
    (image_closure_subset_closure_image ci ⟨D,near,rfl⟩)

assert_kernel_only reconstruction
assert_kernel_only ring_law
assert_kernel_only open_law

end
end TetraStereo.Combinatorics.RingBoundary
