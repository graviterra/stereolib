import TetraStereo.Combinatorics.UniversalOrbitPuckerSwap
import TetraStereo.Combinatorics.UniversalOrbitPopulations

/-! # One change of marking switches every chiral path to forced passage

The same spatial domain supports both experiments. The new determinant
difference vanishes exactly when reversal can superpose the mirror.
All achiral configurations are in one marked proper class.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror

variable {x y z w : ℝ} {p q : Axes}

theorem hand_pose (x y z w : ℝ) : delta (pose x y z w) = z - w := by
  simp [delta,volumeAt,pose,det]

theorem equal_arms (h : Valid x y z w) (e : z = w) : x = y := by
  subst w
  apply (sq_eq_sq₀ h.positive.le h.swap.positive.le).mp
  linarith only [h.1,h.2.1]

theorem at_gate (hp : p ∈ space) (h : hand p = 0) :
    ∃ x z, Valid x x z z ∧ Proper (decode p) (pose x x z z) := by
  obtain ⟨x,y,z,w,g,a⟩ := align ((in_space p).mp hp)
  rw [hand,delta_proper a,hand_pose,sub_eq_zero] at h
  have e := equal_arms g h
  subst y w
  exact ⟨_,_,g,a⟩

theorem gate_iff (hp : p ∈ space) : Chiral paired p ↔ hand p ≠ 0 := by
  apply not_congr
  constructor
  · intro e
    have a := (marked_invariant e).trans (hand_neg p)
    linarith
  intro h
  obtain ⟨x,z,_,a⟩ := at_gate hp h
  let q := encode (pose x x z z)
  have e : orbit paired false p = orbit paired false q := proper_orbit (by
    unfold q; rw [decode_encode]; exact a)
  have g : orbit paired false q = orbit paired false (-q) := by
    apply orbit_proper_iff.mpr
    refine ⟨rev,rev_allowed,?_⟩
    change Proper (decode q) ((-decode q) ∘ rev)
    unfold q
    rw [decode_encode]
    exact symmetric_pose _ _
  exact e.trans (g.trans (orbit_neg e).symm)

theorem forced_passage (hp : p ∈ space) (hc : Chiral paired p) :
    Is paired space p .forced := by
  have nz : ∀ x ∈ locus paired space, hand x ≠ 0 :=
    fun _ h => (gate_iff h.1).mp h.2
  exact ⟨hc,⟨-p,rfl,mirror_path hp⟩,(descriptor _).no_bypass nz p hp⟩

theorem forced_or_achiral (hp : p ∈ space) :
    Is paired space p .forced ∨ Is paired space p .achiral := by
  by_cases c : Chiral paired p
  · exact .inl (forced_passage hp c)
  exact .inr c

theorem never_bypass : occurs allSites paired request .bypass = false := by
  rw [← Bool.not_eq_true,occurs_iff _ _ _ sites_full]
  rintro ⟨p,hp,b⟩
  exact (forced_passage hp (bypass_chiral _ _ _ b)).2.2 b

def sample : Axes := encode (pose 1 (1/2) (Real.sqrt 3/2) 0)

theorem sample_mem : sample ∈ space := by
  rw [in_space,sample,decode_encode]
  apply realize
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  exact ⟨by norm_num,by linarith only [e],by linarith only [e]⟩

theorem sample_chiral : Chiral paired sample := by
  rw [gate_iff sample_mem,hand,sample,decode_encode,hand_pose,sub_zero]
  positivity

theorem same_ring :
    Is labelled space sample .bypass ∧ Is paired space sample .forced ∧
    occurs allSites paired request .forced = true ∧ occurs allSites paired request .bypass = false :=
  ⟨labelled_bypass labelled (fun _ _ h => Fin.ext h) sample_mem,
   forced_passage sample_mem sample_chiral,(occurs_iff _ _ _ sites_full).mpr
    ⟨sample,sample_mem,forced_passage sample_mem sample_chiral⟩,never_bypass⟩

theorem gate_exists : ∃ p ∈ space, ¬ Chiral paired p := by
  obtain ⟨γ,hγ⟩ := mirror_path sample_mem
  obtain ⟨t,e⟩ := ((forced_iff paired space sample).mp same_ring.2.1).2.2 (-sample) rfl γ hγ
  exact ⟨γ t,hγ t,e⟩

theorem gate_parameters (h : Valid x x z z) (g : Valid y y w w) :
    x = y ∧ (z = w ∨ z = -w) := by
  have a : (1-x)^2 = 1/2 := by linarith only [h.2.2]
  have b : (1-y)^2 = 1/2 := by linarith only [g.2.2]
  have xx : 0 ≤ 1-x := by nlinarith only [h.1,sq_nonneg z]
  have yy : 0 ≤ 1-y := by nlinarith only [g.1,sq_nonneg w]
  have e : x = y := by linarith only [(sq_eq_sq₀ xx yy).mp (a.trans b.symm)]
  subst y
  exact ⟨rfl,sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [g.1,h.1])⟩

assert_kernel_only hand_pose
assert_kernel_only equal_arms
assert_kernel_only at_gate
assert_kernel_only gate_iff
assert_kernel_only forced_passage
assert_kernel_only forced_or_achiral
assert_kernel_only never_bypass
assert_kernel_only sample_mem
assert_kernel_only sample_chiral
assert_kernel_only same_ring
assert_kernel_only gate_exists
assert_kernel_only gate_parameters
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
