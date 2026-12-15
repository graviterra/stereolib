import TetraStereo.Combinatorics.UniversalNoiseReport
import TetraStereo.Combinatorics.UniversalMeterStereo
import Mathlib.Data.List.Forall2

/-!
# Noisy spatial observations of mixed stereochemical constraints

One point in three-space per atom must explain all retained channels
and all listed constraints within each hypothesis. Both flags may hold
with different spatial witnesses. No restriction on ring incidence is
needed. Bonds, nonbonds, dot products, cosine bands, handedness, ordered
alkene ligands and disjoint closed segments have the explicit semantics
of UniversalStereo.Realizes. No unlisted exclusion is inferred.

The arithmetic RAM counts coordinate generation, both constraint passes,
elimination and report evaluation. Sensor polynomials are input data.
Batch evaluation also returns the first ambiguity threshold over real
reports. Nonnegative scales give the physical width interpretation.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Stereo
open HexagonCage.Runtime HexagonStrip Work
open UniversalStereo (Constraint Realizes position coordinates compile encode decode)
open UniversalCarbon (sqExpr minus)

variable {I ι : Type}

/-- A polynomial sensor for any list of squared atom-pair distances,
including chords across several rings. -/
def squares (pairs : ι → I × I) (width : ι → ℚ) : Sensor (UniversalStereo.Coord I) ι where
  expr i := sqExpr (minus (position (pairs i).1) (position (pairs i).2))
  width := width

theorem squares_signal (pairs : ι → I × I) (width : ι → ℚ) (p : I → V) :
    signal (squares pairs width) (encode p) =
      fun i => ‖p (pairs i).1 - p (pairs i).2‖^2 := by
  funext i
  rw [signal,squares,UniversalCarbon.eval_sqExpr,UniversalCarbon.realize_minus]
  rfl

variable (P : Sensor (UniversalStereo.Coord I) ι) (t : ℕ)

/-- The same configuration satisfies every constraint and every
nonfaulty measurement. Faults count channels, not atoms. -/
def Witness [Fintype ι] (cs : List (Constraint I)) (r : ℝ) (z : ι → ℝ) : Prop :=
  ∃ p : I → V, Realizes cs p ∧ Fits t (tol P r) (signal P (encode p)) z

theorem squares_iff [Fintype ι] (pairs : ι → I × I) (width : ι → ℚ)
    (cs : List (Constraint I)) (r : ℝ) (z : ι → ℝ) :
    Witness (squares pairs width) t cs r z ↔
      ∃ p : I → V, Realizes cs p ∧
        (Finset.univ.filter fun i => r * |(width i : ℝ)| <
          |‖p (pairs i).1 - p (pairs i).2‖^2 - z i|).card ≤ t := by
  simp only [Witness,squares_signal,Fits]
  rfl

variable [DecidableEq I] (atoms : List I)

theorem explains_iff [Fintype ι] (full : ∀ i, i ∈ atoms) (cs : List (Constraint I))
    (r : ℝ) (z : ι → ℝ) :
    Explains P t (compile atoms cs) r z ↔ Witness P t cs r z := by
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,m⟩
    have eq : encode (decode x) = x := by
      funext i
      cases i
      rfl
    exact ⟨decode x,(UniversalStereo.compile_iff atoms cs x full).mp h,by rwa [eq]⟩
  rintro ⟨p,h,m⟩
  refine ⟨_,⟨encode p,(UniversalStereo.compile_iff atoms cs _ full).mpr ?_,rfl⟩,m⟩
  rwa [UniversalStereo.decode_encode]

def templateCost : Constraint I → ℕ
  | .disjoint .. => 116
  | _ => 1

omit [DecidableEq I] in
theorem constraint_steps (c : Constraint I) : (constraintM c).steps = templateCost c := by
  cases c <;> simp [constraintM,templateCost,unitOp,Meter.localOp,contactM_steps]

def passCost (cs : List (Constraint I)) :=
  cells atoms (fun i => loop atoms.length 1 +
    loop (atoms.filter fun j => decide (i ≠ j)).length 8 + 1) +
  cells cs templateCost + 1

theorem pass_steps (cs : List (Constraint I)) :
    (stereoCompileM atoms cs).steps = passCost atoms cs := by
  simp only [stereoCompileM,Meter.both,pairListM,allListM,Meter.next,select,
    unitOp,vecEqM,Meter.localOp,cells_const,constraint_steps,passCost]
  rfl

variable (A B : List (Constraint I))

def prepareM :=
  (stereoVarsM atoms).both
    ((stereoCompileM atoms A).both (stereoCompileM atoms B) Prod.mk) Prod.mk

def prepareCost := 1 + atoms.length * 11 + (passCost atoms A + passCost atoms B + 1) + 1

theorem prepareM_out :
    (prepareM atoms A B).out = (coordinates atoms,compile atoms A,compile atoms B) := by
  simp only [prepareM,Meter.both,stereoVarsM_out,stereoCompileM_out]

theorem prepareM_steps : (prepareM atoms A B).steps = prepareCost atoms A B := by
  simp only [prepareM,Meter.both,stereoVarsM_steps,pass_steps,prepareCost]

def Flags [Fintype ι] (z : ι → ℚ) (r : ℚ) (v : Bool × Bool) : Prop :=
  (v.1 = true ↔ Witness P t A r (fun i => z i)) ∧
  (v.2 = true ↔ Witness P t B r (fun i => z i))

def ambiguous [Fintype ι] (r : ℝ) :=
  0 ≤ r ∧ ∃ z, Witness P t A r z ∧ Witness P t B r z

omit [DecidableEq I] in
/-- Ambiguity can also be checked directly on pairs of spatial structures.
At most twice the fault budget may remain separated beyond both widths. -/
theorem ambiguous_pair_iff [Fintype ι] (r : ℝ) :
    ambiguous P t A B r ↔ 0 ≤ r ∧ ∃ p q : I → V, Realizes A p ∧ Realizes B q ∧
      ¬ Far t (tol P r) (signal P (encode p)) (signal P (encode q)) := by
  constructor
  · rintro ⟨hr,z,⟨p,hp,fp⟩,q,hq,fq⟩
    exact ⟨hr,p,q,hp,hq,(overlap_iff _ _ _ _ (nonnegative P hr)).mp ⟨z,fp,fq⟩⟩
  rintro ⟨hr,p,q,hp,hq,h⟩
  obtain ⟨z,fp,fq⟩ := (overlap_iff _ _ _ _ (nonnegative P hr)).mpr h
  exact ⟨hr,z,⟨p,hp,fp⟩,q,hq,fq⟩

variable [DecidableEq ι] (is : List ι)

def queryM (z : ι → ℚ) (r : ℚ) :=
  (prepareM atoms A B).next fun g => Noise.queryM P t g.2.1 g.2.2 g.1 is z r

def queryCost :=
  prepareCost atoms A B +
    Noise.queryCost P t (compile atoms A) (compile atoms B) (coordinates atoms) is + 1

def batchM (ss : List (Sample ι)) :=
  (prepareM atoms A B).next fun g => Noise.batchM P t g.2.1 g.2.2 g.1 is ss

def batchCost (n : ℕ) :=
  prepareCost atoms A B +
    Noise.batchCost P t (compile atoms A) (compile atoms B) (coordinates atoms) is n + 1

theorem queryM_steps (z : ι → ℚ) (r : ℚ) :
    (queryM P t atoms A B is z r).steps = queryCost P t atoms A B is := by
  simp only [queryM,Meter.next,prepareM_out,prepareM_steps,Noise.queryM_steps,queryCost]

theorem batchM_steps (ss : List (Sample ι)) :
    (batchM P t atoms A B is ss).steps = batchCost P t atoms A B is ss.length := by
  simp only [batchM,Meter.next,prepareM_out,prepareM_steps,Noise.batchM_steps,batchCost]

variable [Fintype ι] (full : ∀ i, i ∈ atoms) (all : ∀ i, i ∈ is) (nd : is.Nodup)
include full

omit [DecidableEq ι] in
theorem flags_iff (z : ι → ℚ) (r : ℚ) (v : Bool × Bool) :
    Correct P t (compile atoms A) (compile atoms B) z r v ↔ Flags P t A B z r v := by
  simp only [Correct,Flags,explains_iff P t atoms full]

omit [DecidableEq ι] in
theorem ambiguous_iff (r : ℝ) :
    ambiguous P t A B r ↔ 0 ≤ r ∧ ¬ Decodes P t (compile atoms A) (compile atoms B) r := by
  apply and_congr_right
  intro h
  rw [decodes_iff P t _ _ h,not_not]
  simp only [common,h,true_and,explains_iff P t atoms full]

include all nd

theorem queryM_spec (z : ι → ℚ) (r : ℚ) :
    let m := queryM P t atoms A B is z r
    Flags P t A B z r m.out ∧ m.steps = queryCost P t atoms A B is := by
  refine ⟨?_,queryM_steps P t atoms A B is z r⟩
  simp only [queryM,Meter.next,prepareM_out]
  exact (flags_iff P t atoms A B full z r _).mp
    (Noise.queryM_spec P t _ _ _ is (UniversalStereo.covers_coordinates atoms full) all nd z r).1

theorem batchM_spec (ss : List (Sample ι)) :
    let m := batchM P t atoms A B is ss
    List.Forall₂ (fun s v => Flags P t A B s.1 s.2 v) ss m.out.1 ∧
    Choice.Rate.Answer {r | ambiguous P t A B r} m.out.2.1 m.out.2.2 ∧
    m.steps = batchCost P t atoms A B is ss.length := by
  refine ⟨?_,?_,batchM_steps P t atoms A B is ss⟩
  · simp only [batchM,Meter.next,prepareM_out]
    have ans := Noise.batchM_spec P t (compile atoms A) (compile atoms B) (coordinates atoms)
      is (UniversalStereo.covers_coordinates atoms full) all nd ss
    exact ans.1.imp fun s v h => (flags_iff P t atoms A B full s.1 s.2 v).mp h
  simp only [batchM,Meter.next,prepareM_out,ambiguous_iff P t atoms A B full]
  exact (Noise.batchM_spec P t _ _ _ is (UniversalStereo.covers_coordinates atoms full)
    all nd ss).2.1

assert_kernel_only squares_signal
assert_kernel_only squares_iff
assert_kernel_only explains_iff
assert_kernel_only constraint_steps
assert_kernel_only pass_steps
assert_kernel_only prepareM_out
assert_kernel_only prepareM_steps
assert_kernel_only queryM_steps
assert_kernel_only batchM_steps
assert_kernel_only flags_iff
assert_kernel_only ambiguous_pair_iff
assert_kernel_only ambiguous_iff
assert_kernel_only queryM_spec
assert_kernel_only batchM_spec
end TetraStereo.Combinatorics.Universal.Noise.Stereo
