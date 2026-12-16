import TetraStereo.Combinatorics.UniversalExchangeUnitDomain
import TetraStereo.Combinatorics.UniversalExchangeUnitPose

/-! # The gcd criterion on a common backbone with perpendicular unit pendants -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
open UniversalStereo Set HexagonStrip HexagonCage

variable {n : ℕ} [NeZero n] {p : ℕ} (hn : 3 ≤ n)

theorem metric_pose (p : ℕ) (u : Circle) : metric (n := n) (pose p u) := by
  intro i j
  simp only [base,side,eval_pairSquare]
  exact ⟨backbone_same p p u u i j 1,pythagorean p u i j⟩

include hn

theorem pose_ok (hp : p.Prime) (u : Circle) : pose p u ∈ admissible n := by
  obtain ⟨c,hc,f⟩ := vol_pose hn
  have e (i : ZMod n) : (orientation i).eval (pose p u) = c * height p (i,true) := by
    rw [orientation,eval_anchoredVolume]
    exact f p u i
  have a : (orientation (0 : ZMod n)).eval (pose p u) = c := by simp [e,height]
  have small : (1:ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have b : (orientation (1 : ZMod n)).eval (pose p u) = -c := by
    simp [e,height,small,hp.not_dvd_one]
  refine (admitted _).mpr ⟨distinct _ _,metric_pose _ _,fun i => ?_,?_⟩
  · by_cases l : p ∣ i.val <;> simp [e,height,hc,l]
  rcases lt_or_gt_of_ne hc with l|l
  · exact ⟨⟨1,by linarith only [l,b]⟩,⟨0,by linarith only [l,a]⟩⟩
  exact ⟨⟨0,by linarith only [l,a]⟩,⟨1,by linarith only [l,b]⟩⟩

/-- The path is an axial rotation. All pair distances, including nonbonded
ones, stay unchanged along this particular witness. -/
theorem multiple (hp : p.Prime) (b : p ∣ n) {k : ℕ} (u : p ∣ k) :
    Moves (marking n) (admissible n) (pose p 1) (step n ^ k) := by
  refine ⟨by rw [step_pow]; exact shift_allowed _,?_⟩
  rw [rotate_eq b u]
  suffices ∀ v : Circle, JoinedIn (admissible n) (pose p 1) (pose p v) from this _
  intro v
  have l : JoinedIn univ (0:ℝ) (Complex.arg v) :=
    joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
  have e := l.map Circle.exp.continuous
  rw [Circle.exp_zero,Circle.exp_arg] at e
  apply (e.map (pose_cont n p)).mono
  rintro _ ⟨z,_,rfl⟩
  exact pose_ok hn hp z

/-- Even an infinite set of requested rotations has a single admissible
starting geometry exactly when the ring size and all exponents share a prime. -/
theorem exact_criterion (K : Set ℕ) :
    realizes n (admissible n) K ↔ ¬ n.Coprime (Nat.setGcd K) :=
  gcd_test no_step (fun _ hp pn => ⟨_,multiple hn hp pn dvd_rfl⟩) K

theorem fixed_backbone (K : Set ℕ) :
    realizes n (admissible n) K ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        ∀ k ∈ K, Moves (marking n) (admissible n) (pose p 1) (step n ^ k) := by
  constructor
  · rw [exact_criterion hn,Nat.Prime.not_coprime_iff_dvd]
    rintro ⟨p,hp,b,c⟩
    exact ⟨p,hp,b,fun k hk => multiple hn hp b (Nat.dvd_setGcd_iff.mp c k hk)⟩
  rintro ⟨p,hp,_,a⟩
  exact ⟨_,pose_ok hn hp _,a⟩

theorem unit_sharp {S : Finset ℕ} (sub : S ⊆ n.primeFactors) :
    jointly n (admissible n) S ↔ S ≠ n.primeFactors := by
  constructor
  · rintro ⟨x,hx,a⟩ rfl
    exact no_step x ((moves_primary _ hx _ (NeZero.ne n) (full_turn n)).mpr a)
  intro ne
  obtain ⟨r,hr,b⟩ := Finset.exists_of_ssubset (show S ⊂ n.primeFactors from
    ⟨sub,fun w => ne (Finset.Subset.antisymm sub w)⟩)
  obtain ⟨pr,rn,_⟩ := Nat.mem_primeFactors.mp hr
  refine ⟨_,pose_ok hn pr 1,fun q hq => multiple hn pr rn ?_⟩
  apply Nat.dvd_ordCompl_of_dvd_not_dvd rn
  intro e
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors (sub hq)) pr).mp e
  exact b (eq ▸ hq)

omit hn in
theorem unbounded (r : ℕ) (h : 0 < r) :
    ∃ n ≥ 3, n.primeFactors.card = r ∧
      ∀ S ⊆ n.primeFactors, jointly n (admissible n) S ↔ S ≠ n.primeFactors := by
  obtain ⟨m,hm,c,_⟩ := arbitrary_size r h
  haveI : NeZero m := ⟨by omega⟩
  exact ⟨m,hm,c,fun _ b => unit_sharp hm b⟩

assert_kernel_only metric_pose
assert_kernel_only pose_ok
assert_kernel_only multiple
assert_kernel_only exact_criterion
assert_kernel_only fixed_backbone
assert_kernel_only unit_sharp
assert_kernel_only unbounded
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
