import TetraStereo.Combinatorics.UniversalRingBoundaryDegree
import TetraStereo.Combinatorics.UniversalRingBoundaryRange

/-!
# Recovering the ring frontier by two independent criteria

The general theory asks for branching at some input above the reading.
The orbit calculation shows that this is equivalent to a symmetry gain
at every labelled input above that same reading.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Set Measurement
noncomputable section

variable {I Y : Type} [TopologicalSpace Y] (m : Marking I)
  (S : Set (Table I)) {read : Table I → Y}

theorem project_closed (h : Faithful m read) (cl : IsClosedMap read)
    (stable : Stable m S) : IsClosedMap (project read S) := by
  intro V hv
  obtain ⟨U,u,rfl⟩ := isClosed_induced_iff.mp hv
  refine isClosed_induced_iff.mpr ⟨read '' U,cl U u,?_⟩
  ext y
  constructor
  · rintro ⟨F,f,e⟩
    obtain ⟨E,he,d⟩ := y.property
    obtain ⟨g,a,rfl⟩ := (h E F).mp (d.trans e.symm)
    exact ⟨⟨_,stable g a E he⟩,f,Subtype.ext e⟩
  rintro ⟨E,e,rfl⟩
  exact ⟨E.val,e,rfl⟩

variable [Fintype I] [DecidableEq I]

omit [TopologicalSpace Y] [Fintype I] [DecidableEq I] in
theorem project_degree (h : Faithful m read) (stable : Stable m S) (y : read '' S) :
    degree (project read S) y = labelCount read y.val := by
  have eq : Subtype.val '' fiber (project read S) y = {F | read F = y.val} := by
    ext F
    constructor
    · rintro ⟨E,e,rfl⟩
      exact congrArg Subtype.val (show project read S E = y from e)
    intro e
    obtain ⟨D,d,r⟩ := y.property
    obtain ⟨g,a,rfl⟩ := (h D F).mp (r.trans (Eq.symm e))
    exact ⟨⟨_,stable g a D d⟩,Subtype.ext e,rfl⟩
  rw [degree,labelCount,← eq,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem measured_branch (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (stable : Stable m S) (y : read '' S) :
    y ∈ frontier (steady read (read '' S)) ↔
      ∃ D : S, project read S D = y ∧ Branch (project read S) D := by
  have eq : steady read (read '' S) = constantPart (project read S) := by
    ext z
    simp only [steady, constantPart,Set.mem_setOf_eq,project_degree m S h stable]
  have size (z : read '' S) :
      0 < degree (project read S) z ∧ degree (project read S) z ≤ (groupList m).card := by
    obtain ⟨D,d,r⟩ := z.property
    rw [project_degree m S h stable,← r]
    let E : S := ⟨D,d⟩
    refine ⟨label_pos m S h E,?_⟩
    have pos : 0 < (fixes m S E).card := Finset.card_pos.mpr
      ⟨_,(mem_fixes _ _ _ _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩⟩
    rw [← label_formula m S h E]
    exact Nat.le_mul_of_pos_right _ pos
  rw [eq]
  exact Measurement.frontier_iff (project_open m S h cl stable) (project_closed m S h cl stable)
    (fun z => Set.finite_of_ncard_pos (size z).1) (project_cont S ct)
    ⟨_,fun z => (size z).2⟩ y

theorem some_iff_every (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (stable : Stable m S) (y : read '' S) :
    (∃ D : S, project read S D = y ∧ Branch (project read S) D) ↔
      ∀ E : S, project read S E = y → Emerges m S E := by
  rw [← measured_branch m S h ct cl stable y]
  constructor
  · rintro b E rfl
    exact (steady_frontier m S h ct cl stable E).mp b
  intro all
  obtain ⟨D,d,r⟩ := y.property
  have e : project read S ⟨D,d⟩ = y := Subtype.ext r
  exact e ▸ (steady_frontier m S h ct cl stable ⟨D,d⟩).mpr (all _ e)

assert_kernel_only project_closed
assert_kernel_only project_degree
assert_kernel_only measured_branch
assert_kernel_only some_iff_every

end
end TetraStereo.Combinatorics.RingBoundary
