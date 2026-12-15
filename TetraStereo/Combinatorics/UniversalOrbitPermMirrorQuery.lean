import TetraStereo.Combinatorics.UniversalOrbitPermMirror

/-!
# End-to-end arithmetic programs for mirror classification

The inputs are a marked graph, a coordinate formula and one requested
outcome. Occurrence and universality decide whether some or all valid
poses have that outcome. Verification pins one algebraic record.
Extraction supplies such a record when the outcome occurs.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open HexagonCage.Runtime Work UniversalStereo

variable {I : Type} [DecidableEq I] (atoms : List I) (m : Marking I) (f : Formula (XYZ I))
  (s : Outcome) (r : Record (XYZ I))

def occursM := (prepareM atoms m f s).next fun p => decideSatM p.1 p.2

def occursCost := prepareCost atoms m f s + work (coordinates atoms) (query atoms m f s) + 1

@[simp] theorem occursM_out : (occursM atoms m f s).out = occurs atoms m f s := by
  simp only [occursM,Meter.next,prepareM_out,decideSatM_out,occurs]

theorem occursM_steps : (occursM atoms m f s).steps = occursCost atoms m f s := by
  simp only [occursM,Meter.next,prepareM_steps,prepareM_out,decideSatM_steps,occursCost]

def alwaysM := (prepareM atoms m f s).next fun p =>
  (((unitOp p.2.not).localOp f.and).next (decideSatM p.1)).localOp Bool.not

def alwaysCost := prepareCost atoms m f s +
  (1 + 1 + work (coordinates atoms) (f.and (query atoms m f s).not) + 1 + 1) + 1

@[simp] theorem alwaysM_out : (alwaysM atoms m f s).out = always atoms m f s := by
  simp only [alwaysM,Meter.localOp,Meter.next,unitOp,prepareM_out,decideSatM_out,always]

theorem alwaysM_steps : (alwaysM atoms m f s).steps = alwaysCost atoms m f s := by
  simp only [alwaysM,Meter.localOp,Meter.next,unitOp,prepareM_out,prepareM_steps,
    decideSatM_steps,alwaysCost]

def pinnedM := (prepareM atoms m f s).next fun p => verifyM p.1 p.2 r

def pinnedCost := prepareCost atoms m f s + verifyCost (coordinates atoms) (query atoms m f s) r + 1

@[simp] theorem pinnedM_out : (pinnedM atoms m f s r).out = pinned atoms m f s r := by
  simp only [pinnedM,Meter.next,prepareM_out,verifyM_out,pinned]

theorem pinnedM_steps : (pinnedM atoms m f s r).steps = pinnedCost atoms m f s r := by
  simp only [pinnedM,Meter.next,prepareM_out,prepareM_steps,verifyM_steps,pinnedCost]

def witnessM := (prepareM atoms m f s).next fun p => produceM p.1 p.2

def witnessCost := prepareCost atoms m f s + produceCost (coordinates atoms) (query atoms m f s) + 1

@[simp] theorem witnessM_out : (witnessM atoms m f s).out = witness atoms m f s := by
  simp only [witnessM,Meter.next,prepareM_out,produceM_out,witness,extract]

theorem witnessM_steps : (witnessM atoms m f s).steps = witnessCost atoms m f s := by
  simp only [witnessM,Meter.next,prepareM_out,prepareM_steps,produceM_steps,witnessCost]

variable {atoms r} [Fintype I] (full : ∀ i, i ∈ atoms)
include full

theorem occursM_spec :
    ((occursM atoms m f s).out = true ↔ ∃ x ∈ domain f, Is m (domain f) x s) ∧
    (occursM atoms m f s).steps = occursCost atoms m f s :=
  ⟨by rw [occursM_out,occurs_iff m f s full],occursM_steps ..⟩

theorem alwaysM_spec :
    ((alwaysM atoms m f s).out = true ↔ ∀ x ∈ domain f, Is m (domain f) x s) ∧
    (alwaysM atoms m f s).steps = alwaysCost atoms m f s :=
  ⟨by rw [alwaysM_out,always_iff m f s full],alwaysM_steps ..⟩

theorem pinnedM_spec {x : XYZ I → ℝ}
    (tags : r.map Prod.fst = coordinates atoms) (hx : States r x) :
    ((pinnedM atoms m f s r).out = true ↔ f.Holds x ∧ Is m (domain f) x s) ∧
    (pinnedM atoms m f s r).steps = pinnedCost atoms m f s r :=
  ⟨by rw [pinnedM_out,pinned_iff m f s full tags hx],pinnedM_steps ..⟩

theorem witnessM_spec :
    ((∃ x ∈ domain f, Is m (domain f) x s) ↔
      ∃ q, (witnessM atoms m f s).out = some q ∧ (∃! x, States q x) ∧
        ∀ x, States q x → (f.Holds x ∧ Is m (domain f) x s) ∧ ∀ i, IsAlgebraic ℚ (x i)) ∧
    (witnessM atoms m f s).steps = witnessCost atoms m f s :=
  ⟨by rw [witnessM_out,← occurs_iff m f s full,witness_iff m f s full],witnessM_steps ..⟩

theorem witnessM_none :
    (witnessM atoms m f s).out = none ↔ ¬ ∃ x ∈ domain f, Is m (domain f) x s := by
  rw [witnessM_out,witness,extract_none (covers_coordinates atoms full)]
  simp only [Formula.Sat,query_iff m f s full]
  rfl

omit [Fintype I] in
theorem witnessM_replay (h : (witnessM atoms m f s).out = some r) :
    (pinnedM atoms m f s r).out = true := by
  rw [witnessM_out,witness] at h
  rw [pinnedM_out,pinned]
  exact extract_verified (covers_coordinates atoms full) h

open Cell in
theorem pinnedM_precision (h : (pinnedM atoms m f s r).out = true) :
    ∃! x, States r x ∧ (f.Holds x ∧ Is m (domain f) x s) ∧
      ∀ i, IsAlgebraic ℚ (x i) ∧
        ∀ k, ∃ c, (i,c) ∈ r ∧ InBox (x i) (enclose c k) ∧ width (enclose c k) = 1/2^k := by
  rw [pinnedM_out,pinned] at h
  simpa only [query_iff m f s full] using verify_precision (covers_coordinates atoms full) h

assert_kernel_only witnessM_none
assert_kernel_only witnessM_replay
assert_kernel_only pinnedM_precision
assert_kernel_only occursM_out
assert_kernel_only occursM_steps
assert_kernel_only alwaysM_out
assert_kernel_only alwaysM_steps
assert_kernel_only pinnedM_out
assert_kernel_only pinnedM_steps
assert_kernel_only witnessM_out
assert_kernel_only witnessM_steps
assert_kernel_only occursM_spec
assert_kernel_only alwaysM_spec
assert_kernel_only pinnedM_spec
assert_kernel_only witnessM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
