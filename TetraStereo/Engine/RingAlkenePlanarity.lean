import TetraStereo.Engine.RingAlkeneForgetting
import TetraStereo.Engine.RingAlkeneStrictReadout

/-!
# What the four projected side products omit

For any selected quartet of rational points the exact rational Rule 3 test
agrees with the real planar alkene predicate. The four-ray reader asks a
different question. Even retaining all four side products can lose the
coplanarity of the senior quartet.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkenePlanarity

open OneCenter RingAlkeneAuxiliary RingAlkeneForgetting
open TetraStereo.Combinatorics.Universal TetraStereo.Combinatorics.UniversalStereo
open TetraStereo.Combinatorics.UniversalCarbon TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace

variable {I : Type}

def points (s : SpatialConfiguration) (h : s.positions.length = 46) (i : Fin 46) :
    CartesianPoint3 :=
  s.positions.get ⟨i.val, by rw [h]; exact i.isLt⟩

def p10 := points sample10 (by decide +kernel)
def p01 := points sample01 (by decide +kernel)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Raw integer length units from the frozen inputs. The reference indices
are the senior ligands in the two reports proved by `spatial_pair`. -/
theorem frozen_products :
    CartesianPoint3.rule3Coplanarity (p10 0) (p10 1) (p10 2) (p10 9) = -48309847017 ∧
    CartesianPoint3.rule3Coplanarity (p01 0) (p01 1) (p01 10) (p01 17) = -311878447040 ∧
    0 < CartesianPoint3.rule3SideProduct (p10 0) (p10 1) (p10 2) (p10 9) ∧
    0 < CartesianPoint3.rule3SideProduct (p01 0) (p01 1) (p01 10) (p01 17) := by
  decide +kernel

theorem frozen_gap :
    fromRaw? fused sample10 0 1 = some (ranked true true) ∧
    fromRaw? fused sample01 0 1 = some (ranked false true) ∧
    ∀ g : Geometry,
      ¬ Constraint.Holds (placement p10) (.alkene 2 0 1 9 g) ∧
      ¬ Constraint.Holds (placement p01) (.alkene 10 0 1 17 g) := by
  refine ⟨spatial_pair.1, spatial_pair.2.1, fun g => ?_⟩
  rw [strict_iff, strict_iff, rule3GeometryOfSpatialReferences?_eq_some_iff,
    rule3GeometryOfSpatialReferences?_eq_some_iff]
  exact ⟨fun h => (by decide : (-48309847017 : ℚ) ≠ 0) (frozen_products.1.symm.trans h.1),
    fun h => (by decide : (-311878447040 : ℚ) ≠ 0) (frozen_products.2.1.symm.trans h.1)⟩

/-- Three synthetic controls with the same arbitrary lengths. In the first
comparison only 9 and 17 move, with their neighbors in the perpendicular
bisector planes. In the second, their four attached H atoms also move.
No fit to empirical bond lengths or energy is intended. -/
private def frame (x y z h : ℚ) : SpatialConfiguration :=
  let ps := (sample10.positions.set 0 ⟨0,0,0⟩).set 1 ⟨5,0,0⟩
  let ps := (ps.set 2 ⟨-5,6,0⟩).set 10 ⟨-5,-6,0⟩
  let ps := (ps.set 8 ⟨13,8,4⟩).set 16 ⟨13,-8,-4⟩
  let ps := (ps.set 30 ⟨9,y+1,h⟩).set 31 ⟨9,y-1,h⟩
  let ps := (ps.set 44 ⟨9,-y-1,-h⟩).set 45 ⟨9,-y+1,-h⟩
  ⟨(ps.set 9 ⟨x,y,z⟩).set 17 ⟨x,-y,-z⟩⟩

def control (t : ℚ) := frame (10-2*t) 5 (4*t) 2
def rotation := frame 10 3 4 6

def flat := points (control 0) (by decide +kernel)
def twisted := points (control 1) (by decide +kernel)
def rotated := points rotation (by decide +kernel)

private theorem injective_of_nodup (s : SpatialConfiguration) (h : s.positions.length = 46)
    (nd : s.positions.Nodup) : Function.Injective (placement (points s h)) := by
  intro i j e
  have c (k : Fin 3) : scalar (points s h) (i,k) = scalar (points s h) (j,k) :=
    Rat.cast_injective (α := ℝ) (congrArg (fun v : V => v k) e)
  have ext (a b : CartesianPoint3) (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) :
      a = b := by
    cases a
    cases b
    rw [CartesianPoint3.mk.injEq]
    exact ⟨x,y,z⟩
  have eq := ext (points s h i) (points s h j) (c 0) (c 1) (c 2)
  unfold points at eq
  exact Fin.ext (congrArg (@Fin.val s.positions.length) (List.nodup_iff_injective_get.mp nd eq))

theorem injective :
    Function.Injective (placement flat) ∧ Function.Injective (placement twisted) ∧
    Function.Injective (placement rotated) := by
  exact ⟨injective_of_nodup (control 0) (by decide +kernel) (by decide +kernel),
    injective_of_nodup (control 1) (by decide +kernel) (by decide +kernel),
    injective_of_nodup rotation (by decide +kernel) (by decide +kernel)⟩

private def square (p : I → CartesianPoint3) (i j : I) :=
  (sqExpr (minus (position i) (position j))).evalQ (scalar p)

private theorem square_cast (p : I → CartesianPoint3) (i j : I) :
    (square p i j : ℝ) = ‖placement p i - placement p j‖ ^ 2 := by
  rw [square, Expr.evalQ_cast, eval_sqExpr, realize_minus]
  rfl

private def equalEdge (e : RawBond) : Bool :=
  if hi : e.source < 46 then
    if hj : e.target < 46 then
      let d := fun p => square (I := Fin 46) p ⟨e.source,hi⟩ ⟨e.target,hj⟩
      decide (d flat = d twisted ∧ d flat = d rotated)
    else false
  else false

theorem fixed_lengths (e : RawBond) (he : e ∈ fused.bonds) :
    ∃ i j : Fin 46, e.source = i.val ∧ e.target = j.val ∧
      ‖placement flat i - placement flat j‖ = ‖placement twisted i - placement twisted j‖ ∧
      ‖placement flat i - placement flat j‖ = ‖placement rotated i - placement rotated j‖ := by
  have all : fused.bonds.all equalEdge = true := by decide +kernel
  have ok := List.all_eq_true.mp all e he
  unfold equalEdge at ok
  split at ok
  · rename_i hi
    split at ok
    · rename_i hj
      simp only [decide_eq_true_eq] at ok
      refine ⟨⟨_, hi⟩, ⟨_, hj⟩, rfl, rfl, ?_, ?_⟩
      · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← square_cast, ← square_cast, ok.1]
      · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← square_cast, ← square_cast, ok.2]
    contradiction
  contradiction

def four (p : Fin 46 → CartesianPoint3) : ℚ × ℚ × ℚ × ℚ :=
  let side := CartesianPoint3.rule3SideProduct (p 0) (p 1)
  (side (p 2) (p 9), side (p 2) (p 17), side (p 10) (p 9), side (p 10) (p 17))

/-- The complete report and even all four scalar products agree. Only the
first of these two frames passes the exact planar Z test. -/
theorem lost_distinction :
    fromRaw? fused (control 0) 0 1 = some (ranked true true) ∧
    fromRaw? fused (control 1) 0 1 = some (ranked true true) ∧
    four flat = four twisted ∧
    Constraint.Holds (placement flat) (.alkene 2 0 1 9 .Z) ∧
    ¬ Constraint.Holds (placement twisted) (.alkene 2 0 1 9 .Z) := by
  have a := spatial (control 0) (by decide +kernel) true false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := spatial (control 1) (by decide +kernel) true false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨a, b, ?_⟩
  rw [strict_iff, strict_iff]
  decide +kernel

private def axisDot (p : Fin 46 → CartesianPoint3) (i j : Fin 46) :=
  (innerExpr (minus (position 1) (position 0)) (minus (position i) (position j))).evalQ (scalar p)

private theorem axisDot_eq (i j : Fin 46) (h : axisDot flat i j = axisDot rotated i j) :
    ⟪placement flat 1 - placement flat 0, placement flat i - placement flat j⟫_ℝ =
    ⟪placement rotated 1 - placement rotated 0, placement rotated i - placement rotated j⟫_ℝ := by
  have e := congrArg (fun x : ℚ => (x : ℝ)) h
  simp only [axisDot, Expr.evalQ_cast, eval_innerExpr, realize_minus] at e
  exact e

/-- Keep both bends instead of the full products. The same reporter still
assigns Z while the exact Z test changes. All four product signs survive. -/
theorem bends_without_magnitudes :
    ⟪placement flat 1 - placement flat 0, placement flat 2 - placement flat 0⟫_ℝ =
      ⟪placement rotated 1 - placement rotated 0, placement rotated 2 - placement rotated 0⟫_ℝ ∧
    ⟪placement flat 1 - placement flat 0, placement flat 9 - placement flat 1⟫_ℝ =
      ⟪placement rotated 1 - placement rotated 0, placement rotated 9 - placement rotated 1⟫_ℝ ∧
    fromRaw? fused rotation 0 1 = some (ranked true true) ∧
    four flat = (750,-750,-750,750) ∧ four rotated = (450,-450,-450,450) ∧
    ¬ Constraint.Holds (placement rotated) (.alkene 2 0 1 9 .Z) := by
  have c := spatial rotation (by decide +kernel) true false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨axisDot_eq 2 0 (by decide +kernel), axisDot_eq 9 1 (by decide +kernel), c, ?_⟩
  rw [strict_iff]
  decide +kernel

open RingAlkeneStrictReadout RingAlkeneReportSign

/-- Direct calls to the two-answer API. Only the baseline has both answers. -/
theorem control_views :
    view? fused (control 0) 0 1 = some (.Z, true) ∧
    view? fused (control 1) 0 1 = some (.Z, false) ∧
    view? fused rotation 0 1 = some (.Z, false) := by
  unfold view?
  rw [lost_distinction.1, lost_distinction.2.1, bends_without_magnitudes.2.2.1]
  decide +kernel

theorem frozen_views :
    view? fused sample10 0 1 = some (.Z, false) ∧
    view? fused sample01 0 1 = some (.Z, false) := by
  unfold view?
  rw [spatial_pair.1, spatial_pair.2.1]
  decide +kernel

abbrev Edge := {e : RawBond // e ∈ fused.bonds}

noncomputable def lengths (s : SpatialConfiguration) (e : Edge) : ℝ :=
  ‖placement (point s) e.val.source - placement (point s) e.val.target‖

private theorem at_index (s : SpatialConfiguration) (h : s.positions.length = 46) (i : Fin 46) :
    placement (point s) i.val = placement (points s h) i := by
  have mem : i.val < s.positions.length := by rw [h]; exact i.isLt
  have same : point s i.val = points s h i := by
    rw [point, List.getElem?_eq_getElem mem]
    rfl
  ext k
  change (scalar (point s) (i.val,k) : ℝ) = (scalar (points s h) (i,k) : ℝ)
  simp only [scalar, same]

theorem same_lengths : lengths (control 0) = lengths (control 1) ∧
    lengths (control 0) = lengths rotation := by
  have each (e : Edge) :
      lengths (control 0) e = lengths (control 1) e ∧
      lengths (control 0) e = lengths rotation e := by
    obtain ⟨i,j,hi,hj,ht,hr⟩ := fixed_lengths e.val e.property
    unfold lengths
    rw [hi, hj, at_index (control 0) (by decide +kernel) i,
        at_index (control 0) (by decide +kernel) j,
        at_index (control 1) (by decide +kernel) i,
        at_index (control 1) (by decide +kernel) j,
        at_index rotation (by decide +kernel) i, at_index rotation (by decide +kernel) j]
    exact ⟨ht,hr⟩
  exact ⟨funext fun e => (each e).1, funext fun e => (each e).2⟩

/-- Even an arbitrary mathematical decoder of all the lengths, the full
projected report and all four signed products cannot recover strict E/Z. -/
theorem no_decoder :
    ¬ ∃ read : Option Report → (Edge → ℝ) → (ℚ × ℚ × ℚ × ℚ) → Option AlkeneEZ,
      ∀ s : SpatialConfiguration, ∀ h : s.positions.length = 46,
        read (fromRaw? fused s 0 1) (lengths s) (four (points s h)) =
          RingAlkeneStrictReadout.exact? fused s 0 1 := by
  rintro ⟨read, correct⟩
  have a := correct (control 0) (by decide +kernel)
  have b := correct (control 1) (by decide +kernel)
  rw [lost_distinction.1, same_lengths.1, RingAlkeneStrictReadout.exact?, control_views.1] at a
  rw [lost_distinction.2.1, RingAlkeneStrictReadout.exact?, control_views.2.1] at b
  have equal := congrArg (read (some (ranked true true)) (lengths (control 1)))
    lost_distinction.2.2.1
  have absurd : some AlkeneEZ.Z = none := a.symm.trans (equal.trans b)
  contradiction

assert_kernel_only control_views
assert_kernel_only frozen_views
assert_kernel_only same_lengths
assert_kernel_only no_decoder
assert_kernel_only frozen_products
assert_kernel_only frozen_gap
assert_kernel_only injective
assert_kernel_only fixed_lengths
assert_kernel_only lost_distinction
assert_kernel_only bends_without_magnitudes

end TetraStereo.Engine.RingAlkenePlanarity
