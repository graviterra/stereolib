import Mathlib.Tactic.FinCases
import TetraStereo.Engine.RingChairEnsemble
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact transfer from screened integer placements to a real ensemble
The common observed short signal can be matched at every population.
For the longer signal the floor in RingChairEnsemble applies even to
other real geometries satisfying the local inequalities.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingChairTransfer

open RingGeometryScreen RingProtonSignal RingMethylChair RingChairEnsemble RingVicinal
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev QV := ℚ × ℚ × ℚ
def pos (g : Geometry) (i : Nat) : QV :=
  let x := get g i
  (x.1/1000000,x.2.1/1000000,x.2.2/1000000)

def inner (x y : QV) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def good (d u w : QV) : Prop :=
  (152/100)^2 ≤ inner d d ∧ inner d d ≤ (154/100)^2 ∧
  inner u u ≤ (11/10)^2 ∧ inner w w ≤ (11/10)^2 ∧
  0 ≤ -inner u d ∧ -inner u d ≤ 3/5 ∧ 0 ≤ inner w d ∧ inner w d ≤ 3/5
def signQ (d u w : QV) : Prop := inner d d * inner u w + (-inner u d)*inner w d < 0
def rq (d u w : QV) := (1000000 : ℚ) / inner (d+w-u) (d+w-u) ^ 3
def qD (g : Geometry) (c : Nat) := pos g 4 - pos g c
def qU (g : Geometry) (c : Nat) := pos g (2*c+8) - pos g c
def qW (g : Geometry) (j : Nat) := pos g j - pos g 4
def dual (g : Geometry) (P : QV → QV → QV → Prop) :=
  P (qD g 3) (qU g 3) (qW g 15) ∧ P (qD g 5) (qU g 5) (qW g 15)
def qr (g : Geometry) (j : Nat) :=
  rq (qD g 3) (qU g 3) (qW g j) + rq (qD g 5) (qU g 5) (qW g j)

theorem local_ok :
    dual equatorial good ∧ dual axial good ∧ dual tilted good := by
  unfold dual good
  decide +kernel

theorem signs : dual equatorial signQ ∧ ¬dual axial signQ ∧ ¬dual tilted signQ := by
  unfold dual signQ
  decide +kernel

theorem agreement : samples.all (fun g => decide (qr g 16 = short g ∧
    qr g 15 = long g)) = true := by decide +kernel

noncomputable section
def liftV (x : QV) : V := (x.1,x.2.1,x.2.2)
def liftG (g : Geometry) : Placement := fun i => liftV (pos g i)
theorem subV (x y : QV) : liftV x - liftV y = liftV (x-y) := by
  simp [liftV]
theorem addV (x y : QV) : liftV x + liftV y = liftV (x+y) := by
  simp [liftV]
theorem dotV (x y : QV) : dot (liftV x) (liftV y) = ↑(inner x y) := by
  simp [liftV,dot,inner]

theorem at_site (d u w : QV) (h : good d u w) : allowed (liftV d) (liftV u) (liftV w) := by
  unfold allowed RingVicinal.sq
  simp only [dotV]
  obtain ⟨a,b,c,e,f,g,i,j⟩ := h
  have le {p q : ℚ} (hp : p ≤ q) : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
  exact ⟨by simpa using le a,by simpa using le b,by simpa using le c,by simpa using le e,
    by simpa using le f,by simpa using le g,by simpa using le i,by simpa using le j⟩

theorem transfer (g : Geometry) (h : dual g good) : admissible (liftG g) := by
  simp only [admissible,D,U,W,liftG,subV]
  exact ⟨at_site _ _ _ h.1,at_site _ _ _ h.2⟩

theorem signV (d u w : QV) : obtuse (liftV d) (liftV u) (liftV w) ↔ signQ d u w := by
  simp only [obtuse,RingVicinal.sq,dotV,signQ]
  norm_cast

theorem read (g : Geometry) : joint (liftG g) ↔ dual g signQ := by
  simp only [joint,D,U,W,liftG,subV,signV]
  rfl

theorem rate_eq (d u w : QV) : rateV (liftV d) (liftV u) (liftV w) = ↑(rq d u w) := by
  simp only [rateV,RingVicinal.sq,addV,subV,dotV,rq]
  push_cast
  rfl

theorem signal_eq (g : Geometry) (j : Nat) : total (liftG g) j = ↑(qr g j) := by
  simp only [total,D,U,W,liftG,subV,rate_eq,qr,Rat.cast_add]
  rfl

def record (i : Fin 3) : Geometry := if i=0 then equatorial else if i=1 then axial else tilted
def poses (i : Fin 3) : Placement := liftG (record i)

theorem checked (i : Fin 3) :
    tight (record i) = true ∧ assignments (record i) = true ∧ admissible (poses i) ∧
    total (poses i) 16 = (short (record i) : ℝ) ∧ total (poses i) 15 = (long (record i) : ℝ) := by
  have mem : record i ∈ samples := by fin_cases i <;> decide +kernel
  have h := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp screen.2.2.2) _ mem)
  have r := of_decide_eq_true ((List.all_eq_true.mp agreement) _ mem)
  have ha : dual (record i) good := by
    fin_cases i
    · exact local_ok.1
    · exact local_ok.2.1
    · exact local_ok.2.2
  exact ⟨h.1,h.2,transfer _ ha, (signal_eq _ _).trans (congrArg Rat.cast r.1),
    (signal_eq _ _).trans (congrArg Rat.cast r.2)⟩

theorem event : indicator (poses 0) = 1 ∧ indicator (poses 1) = 0 ∧ indicator (poses 2) = 0 :=
  ⟨if_pos ((read _).mpr signs.1),if_neg (mt (read _).mp signs.2.1),
   if_neg (mt (read _).mp signs.2.2)⟩

/-- Every real population is compatible with one fixed short signal. -/
theorem any_population (t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      avg p poses (fun g => total g 16) = (short equatorial : ℝ) ∧
      avg p poses indicator = t := by
  have f : 0 ≤ (fraction : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ fraction)
  have e : (fraction : ℝ) ≤ 1 := by exact_mod_cast (by decide +kernel : fraction ≤ 1)
  have m : (fraction : ℝ) * short axial + (1-(fraction : ℝ))*short tilted = short equatorial := by
    exact_mod_cast match_short.2.2.2.2
  let p : Fin 3 → ℝ := fun i =>
    if i=0 then t else if i=1 then (1-t)*fraction else (1-t)*(1-fraction)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact h
    · exact mul_nonneg (sub_nonneg.mpr k) f
    · exact mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr e)
  · rw [Fin.sum_univ_three]
    change t+(1-t)*fraction+(1-t)*(1-fraction) = 1
    ring
  · unfold avg
    simp only [Fin.sum_univ_three, (checked 0).2.2.2.1, (checked 1).2.2.2.1, (checked 2).2.2.2.1]
    change t*short equatorial + (1-t)*fraction*short axial +
      (1-t)*(1-(fraction : ℝ))*short tilted = (short equatorial : ℝ)
    linarith only [congrArg ((1-t) * ·) m]
  · unfold avg
    rw [Fin.sum_univ_three, event.1, event.2.1, event.2.2, mul_zero, mul_zero, mul_one,
      add_zero, add_zero]
    rfl

assert_kernel_only local_ok
assert_kernel_only signs
assert_kernel_only agreement
assert_kernel_only transfer
assert_kernel_only checked
assert_kernel_only event
assert_kernel_only any_population
end
end TetraStereo.Engine.RingChairTransfer
