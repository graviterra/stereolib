import TetraStereo.Combinatorics.UniversalDesignRecord
import TetraStereo.Combinatorics.UniversalNoiseStereo

/-!
# One design shared by a family of three-dimensional stereochemical requests

The atom and parameter lists cover their respective types. Incidence
and the number of rings are unrestricted. The shared polynomial law can
link design parameters to positions. Each word supplies a fresh list
of the seven geometric constraint types, including ordered hands and E/Z.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open HexagonStrip HexagonCage.Runtime Work UniversalStereo UniversalCarbon
open Choice Choice.Orbit.Cut

variable {I P W : Type}

def lengthF (i j : I) (k : P) : Formula (UniversalStereo.Coord I ⊕ P) :=
  let r := Expr.var (.inr k)
  let s := (sqExpr (minus (position i) (position j))).rename Sum.inl
  .and (.le 0 r) (.eq (r*r) s)

theorem lengthF_iff (i j : I) (k : P) (p : I → V) (u : P → ℝ) :
    (lengthF i j k).Holds (Sum.elim (encode p) u) ↔ u k = ‖p i - p j‖ := by
  have v (a : I) :
      Vec.realize (Sum.elim (encode p) u ∘ Sum.inl) (position a) = p a := by ext; rfl
  simp only [lengthF,Formula.Holds,Expr.eval_rename,eval_sqExpr,realize_minus,v,
    Expr.eval_mul,Expr.eval_ofNat,Nat.cast_zero]
  change (0 ≤ u k ∧ u k * u k = ‖p i - p j‖^2) ↔ _
  constructor
  · rintro ⟨h,e⟩
    nlinarith [norm_nonneg (p i - p j)]
  · rintro e
    rw [e]
    exact ⟨norm_nonneg _,(sq _).symm⟩

variable [DecidableEq I] (atoms : List I)
  (cs : W → List (Constraint I)) (law : Formula (UniversalStereo.Coord I ⊕ P))

def spatial : Family (UniversalStereo.Coord I) P W := fun w =>
  ((UniversalStereo.compile atoms (cs w)).rename Sum.inl).and law

def Pose (u : P → ℝ) (w : W) (p : I → V) :=
  Realizes (cs w) p ∧ law.Holds (Sum.elim (encode p) u)

def Matches (D : Formula P) (T : Table W) (u : P → ℝ) :=
  D.Holds u ∧ ∀ w b, T w = some b → ((∃ p, Pose cs law u w p) ↔ b = true)

theorem spatial_iff (full : ∀ i, i ∈ atoms) (u : P → ℝ) (w : W) (x : UniversalStereo.Coord I → ℝ) :
    (spatial atoms cs law w).Holds (Sum.elim x u) ↔ Pose cs law u w (decode x) := by
  have e : encode (decode x) = x := by funext i; cases i; rfl
  simp only [spatial,Formula.Holds,Formula.holds_rename,Pose,e]
  exact and_congr_left' (UniversalStereo.compile_iff atoms (cs w) x full)

theorem possible_iff (full : ∀ i, i ∈ atoms) (u : P → ℝ) (w : W) :
    possible (spatial atoms cs law) u w ↔ ∃ p, Pose cs law u w p := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(spatial_iff atoms cs law full u w x).mp h⟩
  rintro ⟨p,h⟩
  refine ⟨encode p,(spatial_iff atoms cs law full u w _).mpr ?_⟩
  rwa [decode_encode]

variable [DecidableEq P] (ps : List P) (ws : List W) (D : Formula P) (T : Table W)

def synth :=
  (stereoVarsM atoms).next fun xs =>
    ((foldM .top Formula.and (fun w =>
      (((stereoCompileM atoms (cs w)).next (renameFM Sum.inl)).localOp
        (fun g => g.and law)).next fun body =>
          (projectLeftM xs ps body).localOp (fun g => accept g (T w))) ws).localOp
       D.and).next (produceM ps)

def synthCost :=
  let xs := coordinates atoms
  let F := spatial atoms cs law
  1 + atoms.length * 11 +
    (cells ws (fun w =>
      (Noise.Stereo.passCost atoms (cs w) + formulaNodes (UniversalStereo.compile atoms (cs w))
        + 1 + 1) + (projectLeftCost xs ps (F w) + 1) + 1) + 1 +
        produceCost ps (region xs ps ws F D T) + 1) + 1

theorem synth_spec :
    (synth atoms cs law ps ws D T).out =
      (solve (coordinates atoms) ps ws (spatial atoms cs law) D T).out ∧
    (synth atoms cs law ps ws D T).steps = synthCost atoms cs law ps ws D T := by
  rw [(solve_spec ..).1]
  simp only [synth,Meter.next,Meter.localOp,foldM_out,foldM_steps,stereoVarsM_out,
    stereoVarsM_steps,stereoCompileM_out,Noise.Stereo.pass_steps,renameFM_out,renameFM_steps,
    projectLeftM_out,projectLeftM_steps,produceM_out,produceM_steps,synthCost,region,
    front,spatial,Formula.all,extract,and_self]

variable (full : ∀ i, i ∈ atoms) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)
include full hp hw

theorem synth_iff :
    (∃ u, Matches cs law D T u) ↔
      ∃ r, (synth atoms cs law ps ws D T).out = some r ∧ (∃! u, States r u) ∧
        ∀ u, States r u → Matches cs law D T u ∧ ∀ i, IsAlgebraic ℚ (u i) := by
  rw [(synth_spec ..).1]
  simpa only [fits,Matches,possible_iff atoms cs law full] using
    design_iff (spatial atoms cs law) D T (covers_coordinates atoms full) hp hw

theorem synth_none :
    (synth atoms cs law ps ws D T).out = none ↔ ¬∃ u, Matches cs law D T u := by
  rw [(synth_spec ..).1]
  simpa only [fits,Matches,possible_iff atoms cs law full] using
    reject_iff (spatial atoms cs law) D T (covers_coordinates atoms full) hp hw

assert_kernel_only lengthF_iff
assert_kernel_only possible_iff
assert_kernel_only synth_spec
assert_kernel_only synth_iff
assert_kernel_only synth_none
end TetraStereo.Combinatorics.Universal.Design
