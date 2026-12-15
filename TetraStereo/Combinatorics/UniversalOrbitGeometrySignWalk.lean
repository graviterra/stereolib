import TetraStereo.Combinatorics.UniversalOrbitGeometrySignSolve

/-!
# The precise obstruction is an odd closed walk

Each configuration has two copies. A path within the domain or a
proper marked match connects copies on the same sheet. A mirror match
switches sheets. A walk is a finite concatenation of such steps. A
walk between the two copies of one point obstructs every continuous
nonzero pseudoscalar. When the domain is locally path connected, absence
of all such walks suffices, even without any symmetry of the domain.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open Set

variable {I : Type} {m : Marking I} {D : Set (XYZ I → ℝ)}
  {x y : XYZ I → ℝ} {b c : Bool}

/-- The two Boolean labels track the parity of mirror comparisons. -/
inductive Walk (m : Marking I) (D : Set (XYZ I → ℝ)) :
    (XYZ I → ℝ) → Bool → (XYZ I → ℝ) → Bool → Prop
  | path {x y b} (p : JoinedIn D x y) : Walk m D x b y b
  | direct {x y b} (hx : x ∈ D) (hy : y ∈ D) (e : orbit m false x = orbit m false y) :
      Walk m D x b y b
  | mirror {x y b} (hx : x ∈ D) (hy : y ∈ D) (e : orbit m false y = orbit m false (-x)) :
      Walk m D x b y (!b)
  | trans {x y z b c d} (p : Walk m D x b y c) (q : Walk m D y c z d) : Walk m D x b z d

theorem Walk.mem (p : Walk m D x b y c) : x ∈ D ∧ y ∈ D := by
  induction p with
  | path h => exact h.mem
  | direct h k _ | mirror h k _ => exact ⟨h,k⟩
  | trans _ _ hp hq => exact ⟨hp.1,hq.2⟩

theorem Walk.symm (p : Walk m D x b y c) : Walk m D y c x b := by
  induction p with
  | path h => exact .path h.symm
  | direct h k e => exact .direct k h e.symm
  | @mirror u v i h k e =>
    have eq : orbit m false u = orbit m false (-v) := by simpa using (orbit_neg e).symm
    simpa using Walk.mirror (b := !i) k h eq
  | trans _ _ hp hq => exact hq.trans hp

theorem Walk.flip (p : Walk m D x b y c) : Walk m D x (!b) y (!c) := by
  induction p with
  | path h => exact .path h
  | direct h k e => exact .direct h k e
  | mirror h k e => exact .mirror h k e
  | trans _ _ hp hq => exact hp.trans hq

theorem Walk.agree {f : (XYZ I → ℝ) → ℝ} (p : Walk m D x b y c)
    (a : Pseudoscalar m D f) (nz : ∀ x ∈ D, f x ≠ 0) :
    (0 < f x ↔ b = true) ↔ (0 < f y ↔ c = true) := by
  induction p with
  | path h =>
    have pos : 0 < f _ ↔ 0 < f _ := ⟨same_sign a.continuous nz h,same_sign a.continuous nz h.symm⟩
    rw [pos]
  | direct h k e => rw [a.invariant _ h _ k e]
  | @mirror u v i h k e =>
    have neg : 0 < -f u ↔ ¬ 0 < f u := by
      rw [neg_pos,not_lt]
      exact ⟨fun j => j.le,fun j => lt_of_le_of_ne j (nz u h)⟩
    rw [a.reverse u h v k e,neg,Bool.not_eq_true',← Bool.not_eq_true,not_iff_not]
  | trans _ _ hp hq => exact hp.trans hq

theorem Walk.obstruction (p : Walk m D x false x true) {f : (XYZ I → ℝ) → ℝ}
    (a : Pseudoscalar m D f) : ∃ y ∈ D, f y = 0 := by
  by_contra! h
  have eq := p.agree a h
  rcases le_or_gt (f x) 0 with le|gt
  · simp [not_lt.mpr le] at eq
  simp [gt] at eq

def sheet (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) (b : Bool) :=
  {w : (XYZ I → ℝ) × Bool | Walk m D x b w.1 w.2}

theorem Walk.sheet_eq (p : Walk m D x b y c) : sheet m D x b = sheet m D y c :=
  Set.ext fun _ => ⟨fun h => p.symm.trans h,fun h => p.trans h⟩

theorem sheet_eq_iff (hx : x ∈ D) :
    sheet m D x false = sheet m D x true ↔ Walk m D x false x true := by
  refine ⟨fun e => ?_,Walk.sheet_eq⟩
  have h : (x,true) ∈ sheet m D x true := Walk.path (JoinedIn.refl hx)
  rw [← e] at h
  exact h

noncomputable def sheetSign (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) :=
  orient (sheet m D x false) (sheet m D x true)

theorem sheetSign_same (h : Walk m D x false y false) : sheetSign m D y = sheetSign m D x := by
  rw [sheetSign,sheetSign,h.sheet_eq]
  exact congrArg _ h.flip.sheet_eq.symm

theorem sheetSign_spec [LocPathConnectedSpace D]
    (no : ¬ ∃ x, Walk m D x false x true) :
    Pseudoscalar m D (sheetSign m D) ∧ ∀ x ∈ D, sheetSign m D x ≠ 0 := by
  refine ⟨⟨continuous_of_components (fun _ _ p => (sheetSign_same (.path p)).symm),
    fun _ h _ k e => sheetSign_same (.direct h k e),?_⟩,?_⟩
  · intro u hu v hv e
    have a : Walk m D u false v true := .mirror hu hv e
    have b : Walk m D u true v false := a.flip
    rw [sheetSign,sheetSign,← a.sheet_eq,← b.sheet_eq]
    exact orient_flip (fun h => no ⟨u,(sheet_eq_iff hu).mp h⟩)
  intro u _
  unfold sheetSign orient
  split <;> norm_num

theorem sheet_criterion [LocPathConnectedSpace D] :
    (∃ f, Pseudoscalar m D f ∧ ∀ x ∈ D, f x ≠ 0) ↔ ¬ ∃ x, Walk m D x false x true := by
  constructor
  · rintro ⟨f,a,nz⟩ ⟨x,p⟩
    obtain ⟨y,hy,e⟩ := p.obstruction a
    exact nz y hy e
  exact fun h => ⟨_,sheetSign_spec h⟩

theorem odd_cycle_iff [DecidableEq I] [Fintype I] {atoms : List I}
    (full : ∀ i, i ∈ atoms) (m : Marking I) (φ : Formula (XYZ I)) :
    solve atoms m φ = none ↔ ∃ x, Walk m (locus m (domain φ)) x false x true := by
  haveI := locus_locPath full m φ
  have h := (solve_iff full m φ).trans sheet_criterion
  simpa using h.not

assert_kernel_only Walk.mem
assert_kernel_only Walk.symm
assert_kernel_only Walk.flip
assert_kernel_only Walk.agree
assert_kernel_only Walk.obstruction
assert_kernel_only Walk.sheet_eq
assert_kernel_only sheet_eq_iff
assert_kernel_only sheetSign_same
assert_kernel_only sheetSign_spec
assert_kernel_only sheet_criterion
assert_kernel_only odd_cycle_iff

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
