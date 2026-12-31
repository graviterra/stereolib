import TetraStereo.Engine.RingDiolCrystal
import TetraStereo.Engine.RingOrientationTransfer

/-!
# Two hands, one relative configuration in a deposited eight-membered ring

Compare a local ordered frame at each hydroxy-bearing carbon to the same
ordered C=C twist. Even the reduced data of two mixed Gram matrices force
a joint sign table. Both rows occur as images in the deposited crystal.
These are orientation signs in the indicated orders, without any assertion
identifying a torsion sign with a particular planar chirality convention.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolRelative

open OneCenter RingDiolCrystal
open RingAlkenePlanarity (placement scalar)
open RingAlkeneReportSign (point)
open RingOrientationTransfer hiding sites
open TetraStereo.Combinatorics.Universal TetraStereo.Combinatorics.UniversalStereo
open TetraStereo.Combinatorics.UniversalCarbon TetraStereo.Combinatorics.HexagonStrip

abbrev Idx := Fin 24
abbrev Model := Idx → V

def pts (s : SpatialConfiguration) (i : Idx) := point s i.val
noncomputable def placed (s : SpatialConfiguration) : Model := placement (pts s)
noncomputable def ref : Model := placed original

/-- C1,O1,C2,C8 and C2,O2,C1,C3. These two frames omit all hydrogen sites. -/
def left : Q Idx := (0,8,1,7)
def right : Q Idx := (1,9,0,2)

/-- C5,C6,C4,C7, with the alkene axis first. -/
def twist : Q Idx := (4,5,3,6)

/-- Priority-ordered ligand frames, lowest priority at the origin. -/
def first : Q Idx := (12,8,1,7)
def second : Q Idx := (13,9,0,2)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem inv : placed inverted = -ref := by
  have e : ∀ i : Idx, ∀ j : Fin 3,
      scalar (pts inverted) (i,j) = -scalar (pts original) (i,j) := by decide +kernel
  funext i
  ext j
  change (scalar (pts inverted) (i,j) : ℝ) = -(scalar (pts original) (i,j) : ℝ)
  rw [e, Rat.cast_neg]

theorem distinct : Function.Injective ref := by
  have h : ∀ i : Idx, pts original i =
      RingDiolCrystal.sites.get ⟨i.val, by rw [admitted.2.2.1]; exact i.isLt⟩ := by
    decide +kernel
  intro i j eq
  have c (k : Fin 3) : scalar (pts original) (i,k) = scalar (pts original) (j,k) :=
    Rat.cast_injective (α := ℝ) (congrArg (fun v : V => v k) eq)
  have eq3 (a b : CartesianPoint3) (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) :
      a = b := by cases a; cases b; congr
  have e := eq3 (pts original i) (pts original j) (c 0) (c 1) (c 2)
  rw [h, h] at e
  exact Fin.ext (congrArg (@Fin.val RingDiolCrystal.sites.length)
    (List.nodup_iff_injective_get.mp admitted.2.2.2 e))

private theorem hand_iff (a b c d : Idx) (sign : Sense) :
    ((Constraint.hand a b c d sign).compile position).check (scalar (pts original)) = true ↔
      sign.accepts (vol ref (a,b,c,d)) :=
  (Formula.check_iff _ _).trans
    (Constraint.compile_iff position (fun j => ↑(scalar (pts original) j)) _)

theorem signs :
    vol ref left < 0 ∧ vol ref right < 0 ∧ 0 < vol ref twist ∧
      vol ref first < 0 ∧ vol ref second < 0 := by
  exact ⟨(hand_iff 0 8 1 7 .negative).mp (by decide +kernel),
    (hand_iff 1 9 0 2 .negative).mp (by decide +kernel),
    (hand_iff 4 5 3 6 .positive).mp (by decide +kernel),
    (hand_iff 12 8 1 7 .negative).mp (by decide +kernel),
    (hand_iff 13 9 0 2 .negative).mp (by decide +kernel)⟩

/-- Nine squared-distance contrasts suffice for each frame-to-twist link. -/
def Link (p : Model) (q : Q Idx) : Prop :=
  ∀ i ∈ legs q, ∀ j ∈ legs twist,
    contrast ref q.1 i twist.1 j = contrast p q.1 i twist.1 j

theorem forced {p : Model} {q : Q Idx} (neg : vol ref q < 0) (h : Link p q) :
    vol p q * vol p twist < 0 := by
  rw [← contrast_product (p := ref) (p' := p) (q := q) (r := twist) h]
  exact mul_neg_of_neg_of_pos neg signs.2.2.1

theorem pair_distances : Same ref (placed inverted) := by
  rw [inv]
  exact neg_same ref

theorem link_of_same {p : Model} (h : Same ref p) (q : Q Idx) : Link p q := by
  intro i _ j _
  unfold contrast
  rw [h i twist.1, h q.1 j, h i j, h q.1 twist.1]

/-- Positive signs are recorded as true. The product inequalities in the
forward direction exclude an accidental zero being recorded as false. -/
def Row (p : Model) (a b : Q Idx) (x y z : Bool) : Prop :=
  (x = true ↔ 0 < vol p a) ∧ (y = true ↔ 0 < vol p b) ∧ (z = true ↔ 0 < vol p twist)

theorem rows {a b : Q Idx} (ha : vol ref a < 0) (hb : vol ref b < 0)
    (K : Model → Prop) (enough : ∀ p, K p → Link p a ∧ Link p b)
    (base : K ref) (mirror : K (placed inverted)) (x y z : Bool) :
    (∃ p, Function.Injective p ∧ K p ∧ Row p a b x y z) ↔ x = !z ∧ y = !z := by
  constructor
  · rintro ⟨p,_,h,hx,hy,hz⟩
    have opp (t : Bool) (q : Q Idx) (ht : t = true ↔ 0 < vol p q)
        (hn : vol p q * vol p twist < 0) : t = !z := by
      rcases mul_neg_iff.mp hn with ⟨ht',hz'⟩ | ⟨ht',hz'⟩
      · have nt := ht.mpr ht'
        have nz := mt hz.mp (not_lt.mpr hz'.le)
        simp [nt, Bool.eq_false_iff.mpr nz]
      · have nt := mt ht.mp (not_lt.mpr ht'.le)
        simp [Bool.eq_false_iff.mpr nt, hz.mpr hz']
    exact ⟨opp x a hx (forced ha (enough p h).1), opp y b hy (forced hb (enough p h).2)⟩
  rintro ⟨rfl,rfl⟩
  have ht := signs.2.2.1
  cases z
  · refine ⟨placed inverted, ?_, mirror, ?_⟩
    · rw [inv]
      exact fun i j e => distinct (neg_injective e)
    rw [inv]
    simp [Row, neg_vol, ha, hb, not_lt.mpr ht.le]
  exact ⟨ref, distinct, base, by simp [Row, not_lt.mpr ha.le, not_lt.mpr hb.le, ht]⟩

theorem heavy_only (x y z : Bool) :
    (∃ p, Function.Injective p ∧ (Link p left ∧ Link p right) ∧ Row p left right x y z) ↔
      x = !z ∧ y = !z :=
  rows signs.1 signs.2.1 _ (fun _ h => h)
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    ⟨link_of_same pair_distances _, link_of_same pair_distances _⟩ x y z

theorem all_distances (x y z : Bool) :
    (∃ p, Function.Injective p ∧ Same ref p ∧ Row p first second x y z) ↔
      x = !z ∧ y = !z :=
  rows signs.2.2.2.1 signs.2.2.2.2 _ (fun _ h => ⟨link_of_same h _, link_of_same h _⟩)
    (fun _ _ => rfl) pair_distances x y z

open CertifiedLocalizedCIPInput
open LocalizedGenericMarkedRecalculation (readback?)

/-- Rational value used by the actual four-point descriptor. -/
def qvol (s : SpatialConfiguration) (q : Q Idx) :=
  CartesianPoint3.orientedVolume (pts s q.2.1) (pts s q.2.2.1) (pts s q.2.2.2) (pts s q.1)

theorem qvol_cast (s : SpatialConfiguration) (q : Q Idx) :
    (qvol s q : ℝ) = vol (placed s) q := by
  unfold qvol CartesianPoint3.orientedVolume vol det
  push_cast
  have at0 (i : Idx) : placed s i 0 = ((pts s i).x : ℝ) := rfl
  have at1 (i : Idx) : placed s i 1 = ((pts s i).y : ℝ) := rfl
  have at2 (i : Idx) : placed s i 2 = ((pts s i).z : ℝ) := rfl
  simp only [PiLp.sub_apply, at0, at1, at2]
  ring

private theorem read_q (s : SpatialConfiguration) (size : s.positions.length = 24)
    (a b c d : Idx) :
    readback? (fun i => s.positions[i]?) [b.val,c.val,d.val,a.val] =
      descriptorOfOrientedVolume? (qvol s (a,b,c,d)) := by
  have get (i : Idx) : s.positions[i.val]? = some (pts s i) := by
    have hi : i.val < s.positions.length := by rw [size]; exact i.isLt
    simp [pts, point, List.getElem?_eq_getElem hi]
  simp [readback?, List.mapM_cons, get, descriptorOfPriorityOrderedPoints?, qvol]

/-- For the R/S query include the two modeled hydrogen sites in the two
ligand quartets. A heavy-atom sign alone need not fix a free H coordinate. -/
def Recorded (s : SpatialConfiguration) : Prop :=
  s.positions.length = 24 ∧ Link (placed s) first ∧ Link (placed s) second

def twistBit (s : SpatialConfiguration) : Bool := decide (0 < qvol s twist)

theorem decode_hands (s : SpatialConfiguration) (size : s.positions.length = 24)
    (one : vol (placed s) first * vol (placed s) twist < 0)
    (two : vol (placed s) second * vol (placed s) twist < 0) :
    hands s = if twistBit s then (some .R, some .R) else (some .S, some .S) := by
  have val (q : Q Idx) (hp : vol (placed s) q * vol (placed s) twist < 0) :
      descriptorOfOrientedVolume? (qvol s q) =
        if twistBit s then some .R else some .S := by
    rw [← qvol_cast, ← qvol_cast] at hp
    have e : qvol s q * qvol s twist < 0 := by exact_mod_cast hp
    rcases mul_neg_iff.mp e with ⟨pos,neg⟩ | ⟨neg,pos⟩
    · simp [twistBit, not_lt.mpr neg.le, pos]
    · simp [twistBit, pos, neg]
  have u : hands s =
      (descriptorOfOrientedVolume? (qvol s first), descriptorOfOrientedVolume? (qvol s second)) :=
    Prod.ext (read_q s size 12 8 1 7) (read_q s size 13 9 0 2)
  rw [u, val _ one, val _ two]
  cases twistBit s <;> rfl

theorem recorded_hands (s : SpatialConfiguration) (h : Recorded s) :
    hands s = if twistBit s then (some .R, some .R) else (some .S, some .S) :=
  decode_hands s h.1 (forced signs.2.2.2.1 h.2.1) (forced signs.2.2.2.2 h.2.2)

theorem exact_bit {s t : SpatialConfiguration} (hs : Recorded s) (ht : Recorded t) :
    hands s = hands t ↔ twistBit s = twistBit t := by
  rw [recorded_hands s hs, recorded_hands t ht]
  cases twistBit s <;> cases twistBit t <;> simp

theorem necessary :
    Recorded original ∧ Recorded inverted ∧ Same (placed original) (placed inverted) ∧
    twistBit original ≠ twistBit inverted := by
  have a : Recorded original := ⟨by decide +kernel, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have b : Recorded inverted := ⟨by decide +kernel, link_of_same pair_distances _,
    link_of_same pair_distances _⟩
  refine ⟨a, b, pair_distances, mt (exact_bit a b).mpr ?_⟩
  rw [inversion_pair.2.1, inversion_pair.2.2]
  decide

assert_kernel_only qvol_cast
assert_kernel_only decode_hands
assert_kernel_only recorded_hands
assert_kernel_only exact_bit
assert_kernel_only necessary

assert_kernel_only inv
assert_kernel_only distinct
assert_kernel_only signs
assert_kernel_only forced
assert_kernel_only pair_distances
assert_kernel_only link_of_same
assert_kernel_only rows
assert_kernel_only heavy_only
assert_kernel_only all_distances

end TetraStereo.Engine.RingDiolRelative
