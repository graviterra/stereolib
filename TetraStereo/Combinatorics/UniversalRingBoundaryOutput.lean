import TetraStereo.Combinatorics.UniversalRingBoundarySystem
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A frontier inside the unlabelled measurement space itself

Attach the largest absolute table entry to a continuous faithful sensor.
This preserves its fibers and makes it a closed map on the whole table
space. Thus even for an unbounded open placement window, symmetric
reports form a relatively closed set in the actual output range.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Set HexagonStrip
noncomputable section

variable {I Y : Type} [Fintype I] {m : Marking I} {read : Table I → Y}

def sized (read : Table I → Y) (D : Table I) := (‖D‖,read D)

theorem norm_relabel (g : Perm I) (D : Table I) : ‖relabel g D‖ = ‖D‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ij =>
      norm_le_pi_norm D (g ij.1,g ij.2)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro ⟨i,j⟩
  simpa only [relabel,apply_symm_apply] using
    norm_le_pi_norm (relabel g D) (g.symm i,g.symm j)

theorem sized_faithful (h : Faithful m read) : Faithful m (sized read) := by
  intro E F
  rw [← h E F]
  refine ⟨fun eq => congrArg Prod.snd eq,fun eq => ?_⟩
  obtain ⟨g,_,rfl⟩ := (h E F).mp eq
  exact Prod.ext (norm_relabel g E).symm eq

omit [Fintype I] in
theorem transport {E F : Table I} (h : Faithful m read) (e : read E = read F)
    (s : Symmetric m E) : Symmetric m F := by
  obtain ⟨g,a,rfl⟩ := (h E F).mp e
  obtain ⟨k,b,ne,p⟩ := s
  refine ⟨(g.trans k).trans g.symm,(a.trans b).trans a.symm,?_,?_⟩
  · intro iden
    apply ne
    apply Equiv.ext
    intro i
    simpa using congrArg g (Equiv.congr_fun iden (g.symm i))
  intro i j
  simp only [Equiv.trans_apply,relabel,apply_symm_apply]
  exact p (g i) (g j)

variable [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
theorem sized_cont (ct : Continuous read) : Continuous (sized read) :=
  continuous_norm.prodMk ct

theorem sized_closed (ct : Continuous read) : IsClosedMap (sized read) := by
  intro S hs
  apply isClosed_of_closure_subset
  rintro ⟨r,y⟩ hy
  let A := {z : ℝ × Y | z.1 < r+1}
  have op : IsOpen A := isOpen_lt continuous_fst continuous_const
  have z : (r,y) ∈ closure (A ∩ sized read '' S) :=
    op.inter_closure ⟨lt_add_one r,hy⟩
  have compact := (isCompact_closedBall (0 : Table I) (r+1)).inter_right hs
  have sub : A ∩ sized read '' S ⊆ sized read '' (Metric.closedBall 0 (r+1) ∩ S) := by
    rintro _ ⟨x,D,d,rfl⟩
    refine ⟨D,⟨?_,d⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_lt (show ‖D‖ < r+1 from x)
  obtain ⟨D,⟨_,d⟩,e⟩ := closure_minimal sub (compact.image (sized_cont ct)).isClosed z
  exact ⟨D,d,e⟩

theorem closed_symmetric (m : Marking I) : IsClosed {D : Table I | Symmetric m D} := by
  simp only [Symmetric, Preserved, Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
  apply isClosed_iUnion_of_finite
  intro g
  refine isClosed_const.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun _ => isClosed_const
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_apply (g i,g j)) (continuous_apply (i,j))

def regular (m : Marking I) (read : Table I → Y) (S : Set (Table I)) :=
  {y : read '' S | y.val ∉ read '' {E | Symmetric m E}}

omit [T2Space Y] in
theorem output_frontier {U : Set (I → V)} (ct : Continuous read) (cl : IsClosedMap read)
    (h : Faithful m read) (hn : 3 ≤ Fintype.card I) (hu : IsOpen U)
    (D : table '' U) :
    (⟨read D.val,D.val,D.property,rfl⟩ : read '' (table '' U)) ∈
      frontier (regular m read (table '' U)) ↔ Symmetric m D.val := by
  let S := table '' U
  let f : S → read '' S := fun E => ⟨read E.val,E.val,E.property,rfl⟩
  have cf : Continuous f := (ct.comp continuous_subtype_val).subtype_mk _
  have reg (E : S) : f E ∈ regular m read S ↔ ¬ Symmetric m E.val := by
    constructor
    · exact fun ok s => ok ⟨_,s,rfl⟩
    · rintro no ⟨F,s,eq⟩
      exact no (transport h eq s)
  have op : IsOpen (regular m read S) :=
    (cl _ (closed_symmetric m)).isOpen_compl.preimage continuous_subtype_val
  have lim : f D ∈ closure (regular m read S) := by
    have sub : f '' {E : S | ¬ Symmetric m E.val} ⊆ regular m read S :=
      Set.image_subset_iff.mpr (fun E e => (reg E).mpr e)
    exact closure_mono sub (image_closure_subset_closure_image cf
      ⟨D,dense_free m U hn hu D,rfl⟩)
  change f D ∈ frontier (regular m read S) ↔ _
  rw [frontier,Set.mem_diff,op.interior_eq,and_iff_right lim,reg,not_not]

assert_kernel_only norm_relabel
assert_kernel_only sized_faithful
assert_kernel_only transport
assert_kernel_only sized_cont
assert_kernel_only sized_closed
assert_kernel_only closed_symmetric
assert_kernel_only output_frontier

end
end TetraStereo.Combinatorics.RingBoundary
