import TetraStereo.Engine.RingAlkeneSphereAudit
import EndocyclicDialkylFace

/-! Read the first unequal addressed nuclear sphere directly from two ligand
occurrences. The construction works for arbitrary outward histories. -/
namespace RingRawFirstDifference
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open RingAlkeneSphereAudit
open OccurrenceNuclearKey OpeningPriorityCertificate AuthoritativeCIPMoleculeCursorRanking
open LocalizedGenericMarkedRecalculation (GoodNode)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private project from TetraStereo.Engine.RingRationalLigand
open private forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_exists from TetraStereo.Engine.RingRawForkExchange

private def step (m : RawMolecule) (p : CanonicalBranchNode) (a : Nat) :=
  (m.canonicalChildren p).find? fun c => c.atom == a && !c.forcedLeaf

private def Located (m : RawMolecule) (n : CanonicalBranchNode) : Prop :=
  GoodNode m n ∧ n.history.head? = some n.atom ∧ n.forcedLeaf = false

private theorem path_good {m} (ad : RawMolecule.Admissible m) (xs : List Nat) {u v}
    (start : Located m u) (walk : xs.foldlM (step m) u = some v) : Located m v := by
  induction xs generalizing u with
  | nil => exact Option.some.inj walk ▸ start
  | cons a rest ih =>
    obtain ⟨w,found,more⟩ := Option.bind_eq_some_iff.mp walk
    have mem := List.mem_of_find?_eq_some found
    have live : w.forcedLeaf = false := by
      have ok := List.find?_some found
      simpa using (Bool.and_eq_true_iff.mp ok).2
    exact ih ⟨start.1.child (fun e he => ⟨(ad.1 e he).1,(ad.1 e he).2.1⟩) mem live,by rw [m.canonicalChildren_history _ _ mem]; rfl,live⟩ more

private theorem located {m : RawMolecule} (ad : m.Admissible) {path n}
    (read : RingChemicalPriority.occurrence? m path = some n) : Located m n := by
  cases path with
  | nil => cases read
  | cons a xs =>
    by_cases h : a < m.atomCount
    · have start : Located m (canonicalCenterRoot a) := by
        refine ⟨⟨by simp [canonicalCenterRoot],by simpa [canonicalCenterRoot] using h⟩,rfl,rfl⟩
      exact path_good ad xs start (by simpa [RingChemicalPriority.occurrence?,step,h] using read)
    · simp [RingChemicalPriority.occurrence?,h] at read

/-- Independent unweighted nuclear observation for ordinary graphs. -/
def nuclearArm? (m : RawMolecule) (h : List Nat) (a : Nat) : Option Table := do
  let n ← RingChemicalPriority.occurrence? m (h ++ [a])
  let t ← RingCoreCopies.occurrenceTree? m (m.atomCount+1) n
  return mapCanonicalAtomicLayers (RingAlkeneLocality.atomicLayers m (m.atomCount+1) (forwardTree t))

/-- All successfully reached ligands have complete production keys. There
is no independent tree, key, identified ring path or sorted-arm hypothesis. -/
theorem nuclear_arm_eq (m : RawMolecule) (dom : Ordinary m) (h : List Nat) (a : Nat) :
    nuclearArm? m h a = (RingEndocyclicClosure.armKey? m h a).map project := by
  cases hit : RingChemicalPriority.occurrence? m (h++[a]) with
  | none => simp [nuclearArm?,RingEndocyclicClosure.armKey?,hit]
  | some n =>
    obtain ⟨good,head,live⟩ := located dom.admitted hit
    obtain ⟨t,built⟩ := tree_exists (m := m) (fun e he => ⟨(dom.admitted.1 e he).1,(dom.admitted.1 e he).2.1⟩) (m.atomCount+1) n (fun _ => good) (by omega)
    have sign := real_of_forcedLeaf_eq_false live
    obtain ⟨k,read,done,rows⟩ := compile dom _ head (good.2 _ (List.mem_of_head?_eq_some head)) (by simp [sign]) built
    simp [nuclearArm?,RingEndocyclicClosure.armKey?,hit,built,read,done,rows,nuclear_key]

/-- The rational read includes exactly the complete production keys, even
if labels are fractional or a historical path fails to resolve. -/
theorem arm_eq (m : RawMolecule) (h : List Nat) (a : Nat) :
    arm? m h a = (RingEndocyclicClosure.armKey? m h a).map project := by
  cases hv : RingChemicalPriority.occurrence? m (h++[a]) with
  | none => simp [arm?,RingEndocyclicClosure.armKey?,hv]
  | some n =>
    simp only [arm?,RingEndocyclicClosure.armKey?,hv,bind,Option.bind_some,RingCompleteAtomicRows.projection_eq]
    cases m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation (m.atomCount+1) n with
    | none => rfl
    | some k => cases done : k.complete <;> simp [RingCompleteAtomicRows.completeRows,done,project]

theorem certificate {m h a b s} (hit : raw? m h a b = some s) :
    ∃ x y, RingEndocyclicClosure.armKey? m h a = some x ∧ RingEndocyclicClosure.armKey? m h b = some y ∧
      RingEndocyclicClosure.rule1a x y = s.sign ∧
      ∀ d, compareTable ((project x).take d) ((project y).take d) = s.through d := by
  unfold raw? at hit
  rw [arm_eq m h a,arm_eq m h b] at hit
  cases hx : RingEndocyclicClosure.armKey? m h a <;> cases hy : RingEndocyclicClosure.armKey? m h b <;>
    simp [hx,hy] at hit
  subst s
  refine ⟨_,_,rfl,rfl,?_,prefixes _ _⟩
  unfold RingEndocyclicClosure.rule1a
  rw [← compare_projection]
  exact full _ _

/-- The exact admissible domain for the ordinary-key bridge used here,
checked once per graph. -/
def ordinary (m : RawMolecule) := admissible? m && decide (m.localizedMancudeEdges = []) &&
  (List.range m.atomCount).all (fun i => decide (m.incidentBondOrderSum i ≤ authoritativeChildSlots))

theorem ordinary_iff (m : RawMolecule) : ordinary m = true ↔ Ordinary m := by
  simp only [ordinary,Bool.and_eq_true,admissible?_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun d => ⟨⟨d.admitted,d.isolated⟩,d.width⟩⟩

end RingRawFirstDifference
assert_kernel_only RingRawFirstDifference.nuclear_arm_eq
assert_kernel_only RingRawFirstDifference.arm_eq
assert_kernel_only RingRawFirstDifference.certificate
