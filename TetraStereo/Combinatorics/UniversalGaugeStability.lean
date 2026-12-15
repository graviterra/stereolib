import TetraStereo.Combinatorics.UniversalGaugeCoordinates

/-! # Stable thresholds and unstable assignments

At a uniform perturbation δ of all scalar readings, a former minimizer
is within 2δ of optimal. For two moving frames the length error itself
changes by at most four times the per-point displacement. No uniqueness
or stability of the optimizing labels is inferred.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

open HexagonStrip
variable {n : ℕ} {p p' q q' : ℝ} {δ : ℝ}

theorem two_gaps (hp : |p-p'| ≤ δ) (hq : |q-q'| ≤ δ) :
    |p-q| ≤ |p'-q'| + 2*δ := by
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith [le_abs_self (p'-q'),neg_le_abs (p'-q')]

theorem drift {a b c d : V} (ha : ‖a-c‖ ≤ δ) (hb : ‖b-d‖ ≤ δ) :
    |‖a-b‖ - ‖c-d‖| ≤ 2*δ := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show a-b-(c-d) = (a-c) - (b-d) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

def Moves (f g : Frames A I) (δ : ℝ) :=
  ∀ a, ‖space (f.ref a) - space (g.ref a)‖ ≤ δ ∧
    ∀ b, ‖space (f.moving a b) - space (g.moving a b)‖ ≤ δ

theorem Moves.symm {f g : Frames A I} (h : Moves f g δ) : Moves g f δ := by
  intro a
  exact ⟨by rw [norm_sub_rev]; exact (h a).1,fun b => by rw [norm_sub_rev]; exact (h a).2 b⟩

theorem transport_bound {f g : Frames A I} {ps : List (A × A)} {x : I → Bool} {ε : ℝ}
    (m : Moves f g δ) (owner : f.owner = g.owner) (ok : Agrees g id ps ε x) :
    Agrees f id ps (ε+4*δ) x := by
  intro p hp
  have e (a : A) : ‖space (f.pose x a) - space (g.pose x a)‖ ≤ δ := by
    rw [Frames.pose,Frames.pose,owner]
    exact (m a).2 _
  exact (two_gaps (drift (m p.1).1 (m p.2).1) (drift (e p.1) (e p.2))).trans
    (add_le_add (ok _ hp) (by linarith))

def runLength (f : Frames A (Fin n)) (ps : List (A × A)) :=
  solve lengthOps (f.rows Prod.mk ps)

noncomputable def optimum (f : Frames A (Fin n)) (ps : List (A × A)) :=
  lengthVal (runLength f ps).1

theorem optimum_le {f g : Frames A (Fin n)} (ps : List (A × A)) (m : Moves f g δ)
    (owner : f.owner = g.owner) (pos : 0 ≤ δ) :
    optimum f ps ≤ optimum g ps + 4*δ := by
  have g₀ := (run_xyz length_interprets length_measure g ps).1
  apply ((run_xyz length_interprets length_measure f ps).2 _).mpr
  exact ⟨add_nonneg g₀.1 (by positivity),_,transport_bound m owner g₀.2⟩

theorem stable {f g : Frames A (Fin n)} (ps : List (A × A)) (m : Moves f g δ)
    (owner : f.owner = g.owner) (pos : 0 ≤ δ) :
    |optimum f ps - optimum g ps| ≤ 4*δ ∧
    Agrees f id ps (optimum f ps + 8*δ) (bits (runLength g ps).2) := by
  have up := optimum_le ps m owner pos
  have down := optimum_le ps m.symm owner.symm pos
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have old : Agrees g id ps (optimum g ps) (bits (runLength g ps).2) :=
    (run_xyz length_interprets length_measure g ps).1.2
  intro p hp
  exact (transport_bound m owner old p hp).trans (by linarith)

assert_kernel_only two_gaps
assert_kernel_only drift
assert_kernel_only transport_bound
assert_kernel_only optimum_le
assert_kernel_only stable

end TetraStereo.Combinatorics.UniversalStereo.Gauge
