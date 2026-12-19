import TetraStereo.Combinatorics.UniversalMolValenceAxisAllPair

/-!
# Opt-in geometry on every ordinary double bond

Scan every explicit double bond of the expanded graph, including an
axis touched only by a mark shared with a fully specified axis. The
original coverage condition on the marks remains in force. Each end
needs a supported wing. A cumulene interior or an oxygen with no
carrier therefore fails compilation, even without slash notation.
Unspecified axes get a local choice on a single common point map.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap)

variable (m : RawMolecule) (q : ℚ)

abbrev Code (m : RawMolecule) := Tilt.Code m

def Conditions (P : Wing m.atomCount → Wing m.atomCount → Prop) : Prop :=
  Covered m ∧ ∀ d ∈ axes m, ∃ a b, Endpoints m d a b ∧ P a b

def Supported : Prop := Conditions m fun _ _ => True

def Holds (p : PointMap m) : Prop := Conditions m (Check q p)

def scan (d : RawBond) : Option (Code m) := do
  let a ← wing? m d.source (arms m d.source d.target)
  let b ← wing? m d.target (arms m d.target d.source)
  return test q position a b

def gather : List RawBond → Option (Code m)
  | [] => some .top
  | d :: ds => do
    let a ← scan m q d
    let b ← gather ds
    return a.and b

def compile? : Option (Code m) :=
  let ds := axes m
  if accounted (markers m) ds then gather m q ds else none

private def Sat (P : Code m → Prop) (x : Option (Code m)) : Prop :=
  ∃ f, x = some f ∧ P f

variable (P : Code m → Prop)

private theorem scan_spec (d : RawBond) :
    Sat m P (scan m q d) ↔ ∃ a b, Endpoints m d a b ∧ P (test q position a b) := by
  simp only [scan,Sat,Endpoints,← wing_iff]
  cases wing? m d.source (arms m d.source d.target) <;>
    cases wing? m d.target (arms m d.target d.source) <;> simp

variable (yes : P .top) (both_ok : ∀ a b, P (a.and b) ↔ P a ∧ P b)
include yes both_ok

private theorem gather_spec (ds : List RawBond) :
    Sat m P (gather m q ds) ↔ ∀ d ∈ ds, Sat m P (scan m q d) := by
  induction ds with
  | nil => simp [Sat,gather,yes]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,gather]
    cases scan m q d <;> cases gather m q ds <;> simp [Sat,both_ok]

private theorem compilation_spec : Sat m P (compile? m q) ↔
    Conditions m (fun a b => P (test q position a b)) := by
  unfold compile?
  dsimp only
  split
  · next h =>
    simp only [Conditions,(accounted_iff m).mp h,true_and,
      gather_spec m q P yes both_ok,scan_spec]
  · next h => simp [Conditions,← accounted_iff,h,Sat]

omit yes both_ok

theorem supported_iff : (compile? m q).isSome = true ↔ Supported m := by
  simpa only [Sat,and_true,Option.isSome_iff_exists,Supported] using
    compilation_spec m q (fun _ => True) trivial (fun _ _ => by simp)

theorem compile_iff (ρ : Coord (Fin m.atomCount) → ℝ) :
    (∃ f, compile? m q = some f ∧ f.Holds ρ) ↔ Holds m q (decode ρ) := by
  have spec := compilation_spec m q (fun f => f.Holds ρ) trivial (fun _ _ => Iff.rfl)
  simpa only [Sat,Holds,decode,test_iff] using spec

theorem realizes {f : Code m} (h : compile? m q = some f) (p : PointMap m) :
    f.Holds (encode p) ↔ Holds m q p := by
  simpa [h,decode_encode] using compile_iff m q (encode p)

theorem supports_marked (h : Supported m) : Axis.Supported m :=
  ⟨h.1,fun d hd => h.2 d (List.mem_filter.mp hd).1⟩

theorem implies_tilt (p : PointMap m) (h : Holds m q p) : Tilt.Holds m q p := by
  refine ⟨h.1,fun d hd => ?_⟩
  obtain ⟨a,b,k,c⟩ := h.2 d (List.mem_filter.mp hd).1
  exact ⟨a,b,k,c.1⟩

/-- Coverage stated directly on the bond list, independently of the scanner. -/
theorem all_double (p : PointMap m) : Holds m q p ↔
    Covered m ∧ ∀ d ∈ m.bonds, d.kind = .double →
      ∃ a b, Endpoints m d a b ∧ Tilt.Check q p a b ∧ ∃ g, Reading q p a b g := by
  simp only [Holds,Conditions,axes,List.mem_filter,beq_iff_eq,and_imp,Check]

theorem planar (p : PointMap m) : Holds m 1 p ↔
    Conditions m (fun a b => Bears p a b ∧
      ∃ g, Visible g (p b.root-p a.root) (p a.fst-p a.root) (p b.fst-p b.root)
        (a.snd.map fun i => p i-p a.root) (b.snd.map fun i => p i-p b.root)) := by
  simp only [Holds,Conditions,Check,Tilt.test_planar,Reading,Rat.cast_one,Tilt.planar_possible,complete_iff]

assert_kernel_only supported_iff
assert_kernel_only compile_iff
assert_kernel_only realizes
assert_kernel_only supports_marked
assert_kernel_only implies_tilt
assert_kernel_only all_double
assert_kernel_only planar

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All
