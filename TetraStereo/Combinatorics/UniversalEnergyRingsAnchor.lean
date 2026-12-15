import TetraStereo.Combinatorics.UniversalEnergyRingsMotion
import TetraStereo.Combinatorics.UniversalEnergyFence
import Mathlib.Topology.Connected.PathConnected

/-!
# Removing the unbounded translation freedom from ring paths

Subtracting one atom's position at each time preserves every sublevel
of an invariant labelled ring. To recover a motion with the prescribed
original endpoints, translate the entire pinned path along the straight
line between the two original anchor positions. The arguments require
neither compactness nor any choice of frame, even at collinear shapes.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Rings

open UniversalStereo HexagonCage HexagonStrip Set

variable {I : Type}

def pinned (D : Formula (UniversalStereo.Coord I)) (a : I) : Formula (UniversalStereo.Coord I) :=
  .and D (.all (List.finRange 3) fun k => .eq (.var (a,k)) 0)

def pinQ (a : I) (x : UniversalStereo.Coord I → ℚ) (c : UniversalStereo.Coord I) : ℚ :=
  x c - x (a,c.2)

def pin (a : I) (x : Point I) (c : UniversalStereo.Coord I) : ℝ :=
  x c - x (a,c.2)

theorem pinned_iff (D : Formula (UniversalStereo.Coord I)) (a : I) (y : Point I) :
    (pinned D a).Holds y ↔ D.Holds y ∧ decode y a = 0 := by
  simp only [pinned, Formula.Holds, Formula.holds_all, List.mem_finRange,
    true_implies, Expr.eval_ofNat, Nat.cast_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext k
    exact h k
  exact fun h k => congrArg (fun v : V => v k) h

theorem pin_realPoint (a : I) (x : UniversalStereo.Coord I → ℚ) :
    realPoint (pinQ a x) = pin a (realPoint x) := by
  funext c
  simp [realPoint,pinQ,pin]

theorem pin_zero (a : I) (x : Point I) : decode (pin a x) a = 0 := by
  ext k
  exact sub_self (x (a,k))

theorem continuous_pin (a : I) : Continuous (pin a) :=
  continuous_pi fun c => (continuous_apply c).sub (continuous_apply (a,c.2))

theorem pin_proper (a : I) (x : Point I) : Proper (decode (pin a x)) (decode x) := by
  refine ⟨LinearIsometryEquiv.refl ℝ _,decode x a,fun _ _ _ => rfl,fun i => ?_⟩
  ext k
  exact sub_add_cancel (x (i,k)) (x (a,k))

/-- Endpoint restoration acts by one translation on all atoms at each time. -/
noncomputable def restore (a : I) (x y : Point I) (γ : Path (pin a x) (pin a y)) :
    Path x y where
  toFun t c := γ t c + ((1 - (t:ℝ)) * x (a,c.2) + (t:ℝ) * y (a,c.2))
  continuous_toFun := by
    apply continuous_pi
    intro c
    have h : Continuous (fun t => γ t c) := (continuous_apply c).comp γ.continuous
    exact h.add (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
  source' := by
    funext c
    simp [pin]
  target' := by
    funext c
    simp [pin]

theorem restore_proper (a : I) (x y : Point I) (γ : Path (pin a x) (pin a y)) (t) :
    Proper (decode (γ t)) (decode (restore a x y γ t)) :=
  ⟨LinearIsometryEquiv.refl ℝ _,
    WithLp.toLp 2 (fun k => (1 - (t:ℝ)) * x (a,k) + (t:ℝ) * y (a,k)),
    fun _ _ _ => rfl, fun _ => rfl⟩

theorem below_pinned (D : Formula (UniversalStereo.Coord I)) (p : Potential (UniversalStereo.Coord I))
    (a : I) (r : ℝ) (z : Point I) :
    z ∈ below (pinned D a) p r ↔ z ∈ below D p r ∧ decode z a = 0 := by
  simp only [below,region,allowed,mem_setOf_eq,pinned_iff]
  tauto

variable [DecidableEq I] (atoms : List I) (cs : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (a : I) (r : ℝ)

theorem below_motion (x y : Point I) (full : ∀ i, i ∈ atoms) (inv : Invariant cs p)
    (m : Proper (decode x) (decode y)) :
    x ∈ below (UniversalStereo.compile atoms cs) p r ↔
      y ∈ below (UniversalStereo.compile atoms cs) p r := by
  change allowed _ _ x ∧ _ ↔ allowed _ _ y ∧ _
  simp only [allowed,UniversalStereo.compile_iff atoms cs _ full]
  change admissible cs p x ∧ _ ↔ admissible cs p y ∧ _
  rw [← inv.hard x y m]
  exact and_congr_right fun hx => by rw [inv.value x y m hx]

theorem pin_mem (x : Point I) (full : ∀ i, i ∈ atoms) (inv : Invariant cs p) :
    pin a x ∈ below (pinned (UniversalStereo.compile atoms cs) a) p r ↔
      x ∈ below (UniversalStereo.compile atoms cs) p r := by
  rw [below_pinned,below_motion atoms cs p r _ _ full inv (pin_proper a x)]
  exact and_iff_left (pin_zero a x)

theorem pin_path (x y : Point I) (full : ∀ i, i ∈ atoms) (inv : Invariant cs p) :
    JoinedIn (below (pinned (UniversalStereo.compile atoms cs) a) p r) (pin a x) (pin a y) ↔
      JoinedIn (below (UniversalStereo.compile atoms cs) p r) x y := by
  constructor
  · rintro ⟨γ,hγ⟩
    refine ⟨restore a x y γ,fun t => ?_⟩
    apply (below_motion atoms cs p r _ _ full inv (restore_proper a x y γ t)).mp
    exact ((below_pinned _ _ _ _ _).mp (hγ t)).1
  rintro ⟨γ,hγ⟩
  exact ⟨γ.map (continuous_pin a),fun t => (pin_mem atoms cs p a r _ full inv).mpr (hγ t)⟩

theorem pin_mem_iff (x : UniversalStereo.Coord I → ℚ)
    (full : ∀ i, i ∈ atoms) (inv : Invariant cs p) :
    realPoint (pinQ a x) ∈ below (pinned (UniversalStereo.compile atoms cs) a) p r ↔
      realPoint x ∈ below (UniversalStereo.compile atoms cs) p r := by
  rw [pin_realPoint]
  exact pin_mem atoms cs p a r _ full inv

theorem pin_path_iff (x y : UniversalStereo.Coord I → ℚ)
    (full : ∀ i, i ∈ atoms) (inv : Invariant cs p) :
    JoinedIn (below (pinned (UniversalStereo.compile atoms cs) a) p r)
      (realPoint (pinQ a x)) (realPoint (pinQ a y)) ↔
      JoinedIn (below (UniversalStereo.compile atoms cs) p r) (realPoint x) (realPoint y) := by
  rw [pin_realPoint,pin_realPoint]
  exact pin_path atoms cs p a r _ _ full inv

assert_kernel_only pinned_iff
assert_kernel_only pin_mem_iff
assert_kernel_only pin_path
assert_kernel_only pin_path_iff

end TetraStereo.Combinatorics.Universal.Energy.Rings
