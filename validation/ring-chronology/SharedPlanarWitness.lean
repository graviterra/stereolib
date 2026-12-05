import SharedFrameCertificate

/-! Semantic agreement when the alkene face is required to be exactly coplanar. -/
namespace SharedPlanarWitness
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary LocalizedGenericMarkedRecalculation
open SharedFrameSeparation SharedFrameCertificate CertifiedLocalizedCIPInput RingMonoalkeneReport.Exocyclic
open private rankAt rank_inj from SharedFrameSeparation
open private side? from TetraStereo.Engine.RingMonoalkeneReport
open private checked_iff from SharedFrameCertificate

private abbrev Face := RingAlkeneAuxiliary.Frame
def atoms (f : Face) := [f.p,f.q,f.a,f.b,f.x,f.y]

/-- All measured quadruples of reference atoms lie in an affine plane. This definition
uses signed volume and permits partially specified coordinate maps. -/
def Planar (f : Face) (g : Geometry) := ∀ a ∈ atoms f, ∀ b ∈ atoms f, ∀ c ∈ atoms f, ∀ d ∈ atoms f,
  ∀ A B C D, g a = some A → g b = some B → g c = some C → g d = some D →
    CartesianPoint3.orientedVolume A B C D = 0

private def point (t z : ℚ) : CartesianPoint3 := ⟨t,t^2,z⟩
private def lifted (rank : Nat → Nat) (i : Nat) : Geometry := fun j =>
  some (point (rank j) (if j = i then 1 else 0))

private theorem planar {rank f i} (outside : i ∉ atoms f) : Planar f (lifted rank i) := by
  intro a ha b hb c hc d hd A B C D Aeq Beq Ceq Deq
  have flat {j} (mem : j ∈ atoms f) : lifted rank i j = some (point (rank j) 0) := by
    simp [lifted,show j ≠ i from fun eq => outside (eq ▸ mem)]
  rw [flat ha] at Aeq; rw [flat hb] at Beq; rw [flat hc] at Ceq; rw [flat hd] at Deq
  cases Aeq; cases Beq; cases Ceq; cases Deq
  simp [CartesianPoint3.orientedVolume,point]

private def height (a b c : ℚ) := (b-a)*(a-c)*(b-c)
private theorem lifted_volume (a b c d A B C D : ℚ) :
    CartesianPoint3.orientedVolume (point a A) (point b B) (point c C) (point d D) =
      A*height b c d - B*height a c d + C*height a b d - D*height a b c := by
  unfold CartesianPoint3.orientedVolume point height
  ring

private theorem donor_read {rank : Nat → Nat} (inj : Function.Injective rank) {i ids}
    (four : (ids : List Nat).length = 4) (nd : ids.Nodup) (inside : i ∈ ids) :
    (readback? (lifted rank i) ids).isSome := by
  rcases ids with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> simp_all only [List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceEqDiff]; try omega
  have distinct : ([((rank a : Nat) : ℚ),rank b,rank c,rank d] : List ℚ).Nodup :=
    nd.map ((Nat.cast_injective (R := ℚ)).comp inj)
  simp [List.nodup_cons] at nd distinct
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  simp only [lifted,readback?,List.mapM_cons,List.mapM_nil,bind,pure,Option.bind_some,
    descriptorOfPriorityOrderedPoints?,lifted_volume]
  have nonzero (v : ℚ) (nz : v ≠ 0) : (descriptorOfOrientedVolume? v).isSome := by
    rcases lt_or_gt_of_ne nz with neg|pos
    · simp [descriptorOfOrientedVolume?,neg]
    · simp [descriptorOfOrientedVolume?,pos,not_lt_of_gt pos]
  apply nonzero
  rcases inside with rfl|rfl|rfl|rfl <;>
    simp (disch := grind) [if_neg,height,sub_eq_zero] <;> grind

private theorem aligned {p q a b x y i} (proper : Proper ⟨p,q,a,b,x,y⟩)
    (outside : i ∉ atoms ⟨p,q,a,b,x,y⟩) (crossA : a ≠ y) (crossB : b ≠ x) :
    cisArm? (lifted (rankAt p q a b x y) i) p q a b x y = some true := by
  simp [Proper] at proper
  simp [atoms] at outside
  by_cases ax : a = x <;> by_cases yy : b = y
  all_goals
    unfold cisArm? side?
    simp only [lifted,List.mapM_cons,List.mapM_nil,pure,bind,Option.bind_some]
    simp (disch := solve | grind) only [rankAt,if_pos,if_neg]
    decide +kernel

private def faceRank (f : Face) := if f.a ≠ f.y ∧ f.b ≠ f.x then rankAt f.p f.q f.a f.b f.x f.y
  else rankAt f.p f.q f.a f.b f.y f.x

def planarProbe (f : Face) (i : Nat) := lifted (faceRank f) i

/-- Lifting one donor neighbour outside the six references preserves exact face planarity.
The projected donor neighbours on the parabola supply a nonzero triangle determinant. -/
theorem probe_reads {f : Face} (proper : Proper f) {i ids} (outside : i ∉ atoms f)
    (four : (ids : List Nat).length = 4) (nd : ids.Nodup) (mem : i ∈ ids) :
    let g := planarProbe f i
    Planar f g ∧ (f.measure g).isSome ∧ (readback? g ids).isSome := by
  refine ⟨planar outside,?_,donor_read (by unfold faceRank; split <;> apply rank_inj) four nd mem⟩
  obtain ⟨p,q,a,b,x,y⟩ := f
  by_cases ok : a ≠ y ∧ b ≠ x
  · simp only [planarProbe,faceRank,if_pos ok,Frame.measure,aligned proper outside ok.1 ok.2]; rfl
  · have rev : Proper ⟨p,q,a,b,y,x⟩ := by simp [Proper] at *; tauto
    have out : i ∉ atoms ⟨p,q,a,b,y,x⟩ := by simp [atoms] at *; tauto
    have other : a ≠ x ∧ b ≠ y := by simp [Proper] at proper; grind
    simp only [planarProbe,faceRank,if_neg ok,Frame.measure]
    rw [cis_exchange _ p q a b y x,aligned rev out other.1 other.2]
    rfl

private theorem flat_order {f g ids} (plane : Planar f g) (four : (ids : List Nat).length = 4)
    (covered : ids ⊆ atoms f) : readback? g ids = none := by
  rcases ids with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> simp_all only [List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceEqDiff]; try omega
  have zero := plane a (covered (by simp)) b (covered (by simp)) c (covered (by simp)) d (covered (by simp))
  cases ea : g a <;> cases eb : g b <;> cases ec : g c <;> cases ed : g d <;>
    simp [readback?,List.mapM_cons,ea,eb,ec,ed,descriptorOfPriorityOrderedPoints?]
  simp [zero _ _ _ _ ea eb ec ed]

/-- Exact criterion for equality on every planar geometry: either the production parity
certificate succeeds, or the donor's four neighbours are forced into the common face plane. -/
theorem agreement_iff {l r : SharedHandFrame} (proper : Proper l.rays) (h : Compatible l r) :
    (∀ g : Geometry, Planar l.rays g → l.outcome? g = r.outcome? g) ↔
      ((pair l r).shared?.isSome ∨ l.firstOrder ⊆ atoms l.rays) := by
  constructor
  · intro agree
    by_cases covered : l.firstOrder ⊆ atoms l.rays
    · exact Or.inr covered
    change ¬ ∀ i ∈ l.firstOrder, i ∈ atoms l.rays at covered
    push_neg at covered
    obtain ⟨i,mem,outside⟩ := covered
    obtain ⟨plane,face,donor⟩ := probe_reads proper outside h.four h.distinct mem
    obtain ⟨hand,measured⟩ := Option.isSome_iff_exists.mp donor
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp face
    apply Or.inl
    rw [checked_iff h]
    exact (RingMonoalkeneCopyAudit.shared_outcome_eq_iff l r _ l.firstOrder h.four h.distinct
      (.refl _) h.second h.otherFirst h.otherSecond (congrArg (fun f : Face => f.measure _) h.rays)
      measured (by rw [← h.rays]; exact hv)).mp (agree _ plane)
  · rintro (ok|covered) g plane
    · exact (complete proper h).mp ok g
    · have left := flat_order plane h.four covered
      have right := flat_order plane (h.otherFirst.length_eq.symm.trans h.four)
        (fun _ mem => covered (h.otherFirst.mem_iff.mpr mem))
      simp [SharedHandFrame.outcome?,left,right]

end SharedPlanarWitness
assert_kernel_only SharedPlanarWitness.probe_reads
assert_kernel_only SharedPlanarWitness.agreement_iff
