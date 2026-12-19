import TetraStereo.Combinatorics.UniversalRingReconstructionCell
import TetraStereo.Combinatorics.UniversalRingReconstructionRecords

/-!
# Identifying a group through joint alignments of pairs

The four-token predicate compares ordered pairs up to simultaneous
reindexing by any site permutation. It does not refer to the unknown
marking. An enumeration of the copies can be in any order.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology
noncomputable section
variable {I Y B : Type} {D E : Table I} {S : Set (Table I)}
  {read : Table I → Y} {m : Marking I}

def joint (P Q R T : Table I) : Prop :=
  ∃ g : Perm I, relabel g P = R ∧ relabel g Q = T

theorem joint_iff (asym : free E) (a b c d : Perm I) :
    joint (relabel a E) (relabel b E) (relabel c E) (relabel d E) ↔
      b * a⁻¹ * c = d := by
  constructor
  · rintro ⟨g,h,k⟩
    have ac : a * g = c := injective asym h
    have bd : b * g = d := injective asym k
    rw [← ac,← bd]
    simp [mul_assoc]
  intro e
  refine ⟨a⁻¹ * c,?_,?_⟩
  · rw [relabel_mul,← mul_assoc,mul_inv_cancel,one_mul]
  · rw [relabel_mul,← mul_assoc,e]

def Observed (R : Records B) (t : B → Table I) : Prop :=
  (∀ x, x ∈ R.items) ∧ ∀ a b c d, R.same a b c d = true ↔ joint (t a) (t b) (t c) (t d)

/-- The correspondence from group elements to observed branch indices
is built only to prove correctness of the anonymous decoder. -/
theorem enumerate (h : Faithful m read) (near : E ∈ cell D) (asym : free E)
    (avail : ∀ g ∈ stabilizer m D, relabel g E ∈ S)
    (t : B ≃ cluster read S D E) :
    ∃ l : B ≃ stabilizer m D, ∀ b, (t b).val = relabel (l b).val E := by
  let v : stabilizer m D → cluster read S D E := fun g =>
    ⟨relabel g.val E,(cluster_iff h near _).mpr
      ⟨avail _ g.property,g.val,g.property,rfl⟩⟩
  have bij : Function.Bijective v := by
    constructor
    · exact fun g k eq => Subtype.ext (injective asym (congrArg Subtype.val eq))
    · intro P
      obtain ⟨_,g,a,e⟩ := (cluster_iff h near _).mp P.property
      exact ⟨⟨g,a⟩,Subtype.ext e⟩
  let w := Equiv.ofBijective v bij
  refine ⟨t.trans w.symm,fun b => ?_⟩
  exact congrArg Subtype.val (w.apply_symm_apply (t b)).symm

theorem anonymous (h : Faithful m read) (near : E ∈ cell D) (asym : free E)
    (avail : ∀ g ∈ stabilizer m D, relabel g E ∈ S)
    (t : B ≃ cluster read S D E) {R : Records B} (obs : Observed R (fun b => (t b).val)) :
    ∃ l : B ≃ stabilizer m D, R.Explains l := by
  obtain ⟨l,e⟩ := enumerate h near asym avail t
  refine ⟨l,obs.1,fun a b c d => ?_⟩
  rw [obs.2]
  dsimp only
  rw [e,e,e,e,joint_iff asym]
  constructor
  · exact fun t => Subtype.ext t
  · exact fun t => congrArg Subtype.val t

theorem group_recovered (h : Faithful m read) (near : E ∈ cell D) (asym : free E)
    (avail : ∀ g ∈ stabilizer m D, relabel g E ∈ S)
    (t : B ≃ cluster read S D E) {R : Records B} (obs : Observed R (fun b => (t b).val)) :
    ∃ ok : R.Sound, letI := R.decoded ok; Nonempty (B ≃* stabilizer m D) := by
  obtain ⟨l,e⟩ := anonymous h near asym avail t obs
  exact ⟨Records.sound e, ⟨Records.equivalence e⟩⟩

theorem identifiable {J Z : Type} {m' : Marking J} {D' E' : Table J}
    {S' : Set (Table J)} {read' : Table J → Z}
    (h : Faithful m read) (near : E ∈ cell D) (asym : free E)
    (avail : ∀ g ∈ stabilizer m D, relabel g E ∈ S)
    (h' : Faithful m' read') (near' : E' ∈ cell D') (asym' : free E')
    (avail' : ∀ g ∈ stabilizer m' D', relabel g E' ∈ S')
    (t : B ≃ cluster read S D E) (u : B ≃ cluster read' S' D' E') {R : Records B}
    (obs : Observed R (fun b => (t b).val)) (obs' : Observed R (fun b => (u b).val)) :
    Nonempty (stabilizer m D ≃* stabilizer m' D') := by
  obtain ⟨_,e⟩ := anonymous h near asym avail t obs
  obtain ⟨_,f⟩ := anonymous h' near' asym' avail' u obs'
  exact Records.unique e f

assert_kernel_only joint_iff
assert_kernel_only enumerate
assert_kernel_only anonymous
assert_kernel_only group_recovered
assert_kernel_only identifiable

end
end TetraStereo.Combinatorics.RingBoundary.Recover
