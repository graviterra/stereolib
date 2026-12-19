import TetraStereo.Combinatorics.UniversalRingBoundaryDecision
import TetraStereo.Combinatorics.UniversalRingBoundaryRange

/-!
# Deciding existence of an unlabelled frontier report

The admissible tables for an unlabelled protocol include every allowed
relabelling of a feasible table. In the formula for the frontier the
disjunction over relabellings is inside the approximation test as well
as at the reported point. A labelled constraint may distinguish sites
that the reporting protocol treats as interchangeable.

The decision only involves polynomial tests over the reals in Cartesian
and distance variables. It is independent of the particular continuous
closed faithful sensor used to present the measurement range.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Query
open Set Equiv Universal UniversalStereo Universal.Choice.Orbit Universal.Energy.Scale
open Decision

variable {I : Type} (atoms : List I) (m : Marking I) (cs : List (Constraint I))

private theorem pairs_full (full : ∀ i, i ∈ atoms) : ∀ x, x ∈ atoms.product atoms :=
  fun _ => List.mem_product.mpr ⟨full _, full _⟩

private def fixedF (g : Perm I) : Formula (I × I) :=
  .all atoms fun i => .all atoms fun j => .eq (.var (g i,g j)) (.var (i,j))

private theorem fixedF_iff (full : ∀ i, i ∈ atoms) (g : Perm I) (D : Table I) :
    (fixedF atoms g).Holds D ↔ Preserved D g := by
  simp [fixedF, Preserved, full]

variable [DecidableEq I]

section Generic

variable (base : I → Formula (I × I))

private def changeF (key : I) (g : Perm I) : Formula (I × I) :=
  .and (fixedF atoms g)
    (closureF (atoms.product atoms) ((base key).and (fixedF atoms g).not) (key,key))

def frontierF : Formula (I × I) :=
  if h : atoms = [] then .bot else
  .and (base (atoms.head h)) (.any (perms atoms m) (changeF atoms base (atoms.head h)))

variable [Fintype I] (full : ∀ i, i ∈ atoms)
  (S : Set (Table I)) (spec : ∀ key D, (base key).Holds D ↔ D ∈ S)
include full spec

private theorem changeF_iff (key : I) (g : Perm I) (D : S) :
    (changeF atoms base key g).Holds D.val ↔
      Preserved D.val g ∧ D ∈ closure {E : S | ¬ Preserved E.val g} := by
  rw [changeF, Formula.Holds, fixedF_iff atoms full,
    closureF_iff _ _ (pairs_full atoms full), closure_subtype]
  have eq : {E : Table I | ((base key).and (fixedF atoms g).not).Holds E} =
      Subtype.val '' {E : S | ¬ Preserved E.val g} := by
    ext E
    simp only [mem_setOf_eq, Formula.Holds, spec, fixedF_iff atoms full]
    constructor
    · rintro ⟨he,ne⟩
      exact ⟨⟨E,he⟩,ne,rfl⟩
    · rintro ⟨e,ne,rfl⟩
      exact ⟨e.property,ne⟩
  rw [eq]

theorem frontierF_iff (D : Table I) :
    (frontierF atoms m base).Holds D ↔ ∃ hd : D ∈ S, Emerges m S ⟨D,hd⟩ := by
  unfold frontierF
  split
  · rename_i h
    refine ⟨False.elim,?_⟩
    rintro ⟨hd,he⟩
    obtain ⟨g,_,ne,_⟩ := emerges_symmetric m _ _ he
    exact ne (Equiv.ext fun i => (List.not_mem_nil (h ▸ full i)).elim)
  · rename_i h
    simp only [Formula.Holds, spec, Formula.holds_any, mem_perms full]
    constructor
    · rintro ⟨hd,g,hg,hc⟩
      exact ⟨hd,g,hg,(changeF_iff atoms base full S spec (atoms.head h) g ⟨D,hd⟩).mp hc⟩
    · rintro ⟨hd,g,hg,hc⟩
      exact ⟨hd,g,hg,(changeF_iff atoms base full S spec (atoms.head h) g ⟨D,hd⟩).mpr hc⟩

end Generic

def saturatedF (key : I) : Formula (I × I) :=
  .any (perms atoms m) fun g =>
    (feasibleF atoms cs key).rename fun ij => (g ij.1,g ij.2)

def outputF := frontierF atoms m (saturatedF atoms m cs)

def check (D : I × I → ℚ) : Bool := (outputF atoms m cs).check D

def existsCheck : Bool := decideSat (atoms.product atoms) (outputF atoms m cs)

variable (full : ∀ i, i ∈ atoms)
include full

section AnySensor
variable {Y : Type} {read : Table I → Y} (h : Faithful m read)
include h

theorem saturatedF_iff (key : I) (D : Table I) :
    (saturatedF atoms m cs key).Holds D ↔ D ∈ saturation read (family cs) := by
  simp only [saturatedF, Formula.holds_any, mem_perms full,
    Formula.holds_rename, feasibleF_iff atoms cs full]
  constructor
  · rintro ⟨g,a,e⟩
    exact ⟨relabel g D,e,((h D _).mpr ⟨g,a,rfl⟩).symm⟩
  rintro ⟨E,e,eq⟩
  obtain ⟨g,a,rfl⟩ := (h D E).mp eq.symm
  exact ⟨g,a,e⟩

variable [Fintype I] [TopologicalSpace Y] (ct : Continuous read) (cl : IsClosedMap read)
include ct cl

theorem outputF_iff (D : Table I) :
    (outputF atoms m cs).Holds D ↔ onBoundary read (read '' family cs) (read D) := by
  let A := saturation read (family cs)
  have img : read '' A = read '' family cs :=
    Set.Subset.antisymm (Set.image_preimage_subset _ _)
      (Set.image_mono (Set.subset_preimage_image _ _))
  have branch (hd : D ∈ A) : onBoundary read (read '' family cs) (read D) ↔
      Emerges m A ⟨D,hd⟩ := by
    rw [← img, ← steady_frontier m A h ct cl (saturation_stable m _ h) ⟨D,hd⟩]
    exact ⟨fun ⟨_,f⟩ => f, fun f => ⟨(project read A ⟨D,hd⟩).property,f⟩⟩
  rw [outputF, frontierF_iff atoms m _ full A (saturatedF_iff atoms m cs full h)]
  exact ⟨fun ⟨hd,f⟩ => (branch hd).mpr f,
    fun f => ⟨f.choose,(branch f.choose).mp f⟩⟩

theorem exists_output_iff :
    existsCheck atoms m cs = true ↔ ∃ y, onBoundary read (read '' family cs) y := by
  rw [existsCheck, decideSat_iff _ _ (pairs_full atoms full), Formula.Sat]
  simp only [outputF_iff atoms m cs full h ct cl]
  constructor
  · exact fun ⟨D,p⟩ => ⟨read D,p⟩
  rintro ⟨y,hy⟩
  obtain ⟨D,_,rfl⟩ := hy.choose
  exact ⟨D,hy⟩

end AnySensor

variable [Fintype I]

/-- Check the output represented by a rational table, with real perturbations. -/
theorem check_iff (D : I × I → ℚ) :
    check atoms m cs D = true ↔
      onBoundary (sensor m) (sensor m '' family cs) (sensor m (fun ij => (D ij : ℝ))) := by
  rw [check, Formula.check_iff]
  exact outputF_iff atoms m cs full (sized_faithful (Probes.faithful m))
    (sized_cont (Probes.continuous_read m)) (sized_closed (Probes.continuous_read m)) _

/-- Decide nonemptiness of the relative frontier in the measurement range.
No invariance of the constraints under relabelling is required. -/
theorem exists_iff :
    existsCheck atoms m cs = true ↔ ∃ y, onBoundary (sensor m) (sensor m '' family cs) y :=
  exists_output_iff atoms m cs full (sized_faithful (Probes.faithful m))
    (sized_cont (Probes.continuous_read m)) (sized_closed (Probes.continuous_read m))

assert_kernel_only frontierF_iff
assert_kernel_only saturatedF_iff
assert_kernel_only outputF_iff
assert_kernel_only exists_output_iff
assert_kernel_only check_iff
assert_kernel_only exists_iff

end TetraStereo.Combinatorics.RingBoundary.Query
