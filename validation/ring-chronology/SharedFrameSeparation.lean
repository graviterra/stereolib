import TetraStereo.Engine.RingMonoalkeneCopyAudit

/-! A single rational coordinate map reads a given alkene face and every ordered
quadruple of distinct atoms, even if donor neighbours occur in the face itself. -/
namespace SharedFrameSeparation
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary LocalizedGenericMarkedRecalculation
open CertifiedLocalizedCIPInput RingMonoalkeneReport.Exocyclic
open private side? from TetraStereo.Engine.RingMonoalkeneReport

/-- Across the two ends exterior references may coincide. Each end must itself
have two different references, both outside the axis. -/
def Proper (f : RingAlkeneAuxiliary.Frame) : Prop := f.p ≠ f.q ∧ f.p ∉ [f.a,f.b,f.x,f.y] ∧
  f.q ∉ [f.a,f.b,f.x,f.y] ∧ f.a ≠ f.b ∧ f.x ≠ f.y

private def curve (t : ℚ) : CartesianPoint3 := ⟨t,t^2,t^3⟩

private theorem volume (a b c d : ℚ) :
    CartesianPoint3.orientedVolume (curve a) (curve b) (curve c) (curve d) =
      (a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d)*(-1) := by
  unfold CartesianPoint3.orientedVolume curve
  ring

private def coord (rank : Nat → Nat) : Geometry := fun i => some (curve (rank i))

private theorem tetra (rank : Nat → Nat) (inj : Function.Injective rank)
    (ids : List Nat) (four : ids.length = 4) (nd : ids.Nodup) :
    (readback? (coord rank) ids).isSome := by
  rcases ids with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> simp_all only [List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceEqDiff]; try omega
  have distinct : ([((rank a : Nat) : ℚ),rank b,rank c,rank d] : List ℚ).Nodup :=
    nd.map ((Nat.cast_injective (R := ℚ)).comp inj)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have v : CartesianPoint3.orientedVolume (curve (rank a)) (curve (rank b)) (curve (rank c)) (curve (rank d)) ≠ 0 := by
    rw [volume]
    simp only [ne_eq,mul_eq_zero,sub_eq_zero]
    tauto
  simp only [coord,readback?,List.mapM_cons,List.mapM_nil,bind,pure,Option.bind_some,
    descriptorOfPriorityOrderedPoints?,descriptorOfOrientedVolume?]
  split <;> simp_all
  exact lt_of_le_of_ne (by assumption) (Ne.symm v)

private def rankAt (p q a b x y i : Nat) :=
  if i = p then 0 else if i = q then 3 else if i = a then 1 else if i = b then 4
  else if i = x then 2 else if i = y then 5 else 6+i

private theorem rank_inj (p q a b x y : Nat) : Function.Injective (rankAt p q a b x y) := by
  intro i j eq
  unfold rankAt at eq
  split_ifs at eq <;> omega

private theorem aligned_face {p q a b x y} (proper : Proper ⟨p,q,a,b,x,y⟩)
    (crossA : a ≠ y) (crossB : b ≠ x) :
    cisArm? (coord (rankAt p q a b x y)) p q a b x y = some true := by
  simp [Proper] at proper
  cases ax : decide (a = x) <;> cases by' : decide (b = y)
  all_goals
    simp only [decide_eq_false_iff_not,decide_eq_true_eq] at ax by'
    unfold cisArm? side?
    simp only [coord,List.mapM_cons,List.mapM_nil,pure,bind,Option.bind_some]
    simp (disch := solve | grind) only [rankAt,if_pos,if_neg]
    decide +kernel

/-- A rational assignment chosen solely from the six reference indices. -/
def probe (f : RingAlkeneAuxiliary.Frame) : Geometry :=
  if f.a ≠ f.y ∧ f.b ≠ f.x then coord (rankAt f.p f.q f.a f.b f.x f.y)
  else coord (rankAt f.p f.q f.a f.b f.y f.x)

/-- No ring length, symmetry, or disjointness between the two ends or the tetrahedron
is required. The map reads every four-neighbour donor simultaneously. -/
theorem probe_reads (f : RingAlkeneAuxiliary.Frame) (proper : Proper f) :
    (f.measure (probe f)).isSome ∧
      ∀ ids : List Nat, ids.length = 4 → ids.Nodup → (readback? (probe f) ids).isSome := by
  obtain ⟨p,q,a,b,x,y⟩ := f
  by_cases align : a ≠ y ∧ b ≠ x
  · simp only [probe,if_pos align]
    exact ⟨by rw [Frame.measure,aligned_face proper align.1 align.2]; rfl,
      tetra _ (rank_inj p q a b x y)⟩
  · have rev : Proper ⟨p,q,a,b,y,x⟩ := by simp [Proper] at *; tauto
    have pairs : a ≠ x ∧ b ≠ y := by simp [Proper] at proper; grind
    have h := aligned_face rev pairs.1 pairs.2
    simp only [probe,if_neg align]
    refine ⟨?_,tetra _ (rank_inj p q a b y x)⟩
    rw [Frame.measure,cis_exchange _ p q a b y x,h]
    rfl

end SharedFrameSeparation
assert_kernel_only SharedFrameSeparation.probe_reads
