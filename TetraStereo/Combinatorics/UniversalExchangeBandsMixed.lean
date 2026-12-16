import TetraStereo.Combinatorics.UniversalExchangeBandsFamily

/-! # One size-independent rule with unbounded simultaneous obstructions -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
open UniversalStereo Set

open Nat

/-- The graph is unchanged. Require both distance bands to occur.
No list of periods, phases, primes or compatible subsets enters this formula. -/
def mixedF (n : ℕ) : Formula (XYZ (Site n)) :=
  let long := fun i : ZMod n => Formula.lt (.rat 3) (rod i)
  let short := fun i : ZMod n => Formula.lt (rod i) (.rat 2)
  (compile (atoms n) []).and
    ((Formula.all (vertices n) fun i => (long i).or (short i)).and
    ((Formula.any (vertices n) long).and (Formula.any (vertices n) short)))

def mixed (n : ℕ) := domain (mixedF n)

variable {n : ℕ} [NeZero n] {x : XYZ (Site n) → ℝ} {P S : Finset ℕ}

theorem mixed_iff (x : XYZ (Site n) → ℝ) :
    x ∈ mixed n ↔ Function.Injective (decode x) ∧
    (∀ i, 3 < (rod i).eval x ∨ (rod i).eval x < 2) ∧
    (∃ i, 3 < (rod i).eval x) ∧ ∃ i, (rod i).eval x < 2 := by
  change (mixedF n).Holds x ↔ _
  unfold mixedF
  rw [Formula.Holds,compile_iff _ _ _ cover]
  simp [Realizes,full]

theorem mixed_forward (h : x ∈ mixed n) (t : ZMod n) : act (shift t) x ∈ mixed n := by
  obtain ⟨inj,safe,⟨i,hi⟩,⟨j,hj⟩⟩ := (mixed_iff _).mp h
  refine (mixed_iff _).mpr ⟨?_,fun k => ?_,⟨i+t,?_⟩,j+t,?_⟩
  · intro l r e
    rw [decoded,decoded] at e
    have u := inj e
    simp only [Prod.mk.injEq,sub_left_inj] at u
    exact Prod.ext u.1 u.2
  · rw [rod_shift]; exact safe _
  · rwa [rod_shift,add_sub_cancel_right]
  rwa [rod_shift,add_sub_cancel_right]

theorem mixed_symmetry (t : ZMod n) : Symmetry (marking n) (mixed n) (shift t) := by
  refine ⟨(symmetry (ds := []) t).1,fun y => ⟨fun h => mixed_forward h t,fun h => ?_⟩⟩
  have b := mixed_forward h (-t)
  have inv : shift (-t) = (shift t)⁻¹ := Op.ext (Equiv.ext (fun i => by
    apply (shift t).perm.eq_symm_apply.mpr
    change (i.1 + -t + t,i.2) = i
    rw [neg_add_cancel_right])) rfl
  rwa [inv,act_inv_act] at b

theorem period_one_impossible (x : XYZ (Site n) → ℝ) :
    ¬ Moves (marking n) (mixed n) x (step n) := by
  intro h
  obtain ⟨_,_,⟨i,hi⟩,⟨j,hj⟩⟩ := (mixed_iff _).mp h.2.source_mem
  let k := (j-i).val
  have b : Moves (marking n) (mixed n) x ((step n)^k) :=
    (dynamic _ _ _ h.2.source_mem).pow_mem h k
  rw [step_pow,show (k : ZMod n) = j-i from ZMod.natCast_zmod_val _] at b
  have v : 3 < (rod j).eval (act (shift (j-i)) x) := by
    rwa [rod_shift,sub_sub_cancel]
  have t := stays_long (fun y hy => ((mixed_iff y).mp hy).2.1) b.2.symm j v
  linarith

theorem mixed_pose {p : ℕ} (hp : p.Prime) (pn : p ∣ n) (u : Circle) :
    pose p u ∈ mixed n := by
  have big := Nat.le_of_dvd (NeZero.pos n) pn
  refine (mixed_iff _).mpr ⟨distinct _ _,fun i => ?_,⟨0,?_⟩,1,?_⟩
  · have a := pose_fits (n := n) p u i
    split at a
    · exact .inl a
    exact .inr a
  · simpa using pose_fits (n := n) p u 0
  have small : (1:ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (hp.one_lt.trans_le big)]
  simpa only [sub_zero,small,if_neg hp.not_dvd_one] using pose_fits (n := n) p u 1

theorem mixed_multiple {p k : ℕ} (hp : p.Prime) (pn : p ∣ n) (b : p ∣ k) :
    Moves (marking n) (mixed n) (pose p 1) (step n ^ k) := by
  refine ⟨by rw [step_pow]; exact mixed_symmetry _,?_⟩
  rw [rotate_eq pn b]
  -- Keep the whole rotating family, since the single-pattern space need not be mixed.
  have path : ∀ u : Circle, JoinedIn (mixed n) (pose p 1) (pose p u) := by
    intro u
    have l : JoinedIn univ (0:ℝ) (Complex.arg u) :=
      joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
    have e := l.map Circle.exp.continuous
    rw [Circle.exp_zero,Circle.exp_arg] at e
    apply (e.map (pose_cont n p)).mono
    rintro _ ⟨v,_,rfl⟩
    exact mixed_pose hp pn v
  exact path _

theorem mixed_probe {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pn : p ∣ n) (ne : q ≠ p) :
    Moves (marking n) (mixed n) (pose p 1) (probe n q) :=
  mixed_multiple hp pn (dvd_ordCompl_of_dvd_not_dvd pn (mt (prime_dvd_prime_iff_eq hq hp).mp ne))

theorem full_turn (n : ℕ) : step n ^ n = 1 := by
  rw [step_pow,ZMod.natCast_self]
  exact Op.ext (Equiv.ext fun i => by change (i.1+0,i.2) = i; simp) rfl

theorem sharp (h : n.primeFactors = P) (sub : S ⊆ P) :
    jointly n (mixed n) S ↔ S ≠ P := by
  subst P
  constructor
  · rintro ⟨x,hx,a⟩ rfl
    exact period_one_impossible x ((moves_primary _ hx _ (NeZero.ne n) (full_turn n)).mpr a)
  intro ne
  obtain ⟨p,hp,b⟩ := Finset.exists_of_ssubset (show S ⊂ n.primeFactors from
    ⟨sub,fun w => ne (Finset.Subset.antisymm sub w)⟩)
  obtain ⟨pr,pn,_⟩ := mem_primeFactors.mp hp
  refine ⟨_,mixed_pose pr pn 1,fun q hq => mixed_probe pr (prime_of_mem_primeFactors (sub hq)) pn ?_⟩
  exact fun e => b (e ▸ hq)

theorem arbitrary_size (r : ℕ) (hr : 0 < r) :
    ∃ n ≥ 3, n.primeFactors.card = r ∧
      ∀ S ⊆ n.primeFactors, jointly n (mixed n) S ↔ S ≠ n.primeFactors := by
  obtain ⟨Q,hQ,size⟩ := infinite_setOf_prime.exists_subset_card_eq r
  have pr : ∀ q ∈ Q, q.Prime := fun _ w => hQ w
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (size.symm ▸ hr)
  have le := (pr q hq).two_le.trans (Nat.le_of_dvd (product_pos pr)
    ((product_iff pr (pr q hq)).mpr hq))
  let n := product Q * product Q
  have big : 3 ≤ n := by unfold n; nlinarith
  haveI : NeZero n := ⟨by omega⟩
  have e : n.primeFactors = Q := by
    ext p
    rw [mem_primeFactors]
    constructor
    · rintro ⟨a,b,_⟩
      exact (product_iff pr a).mp ((a.dvd_mul.mp b).elim id id)
    intro u
    exact ⟨pr _ u,dvd_mul_of_dvd_left ((product_iff pr (pr _ u)).mpr u) _,NeZero.ne _⟩
  exact ⟨n,big,e ▸ size,fun _ b => sharp rfl b⟩

assert_kernel_only mixed_iff
assert_kernel_only mixed_symmetry
assert_kernel_only period_one_impossible
assert_kernel_only mixed_pose
assert_kernel_only mixed_multiple
assert_kernel_only mixed_probe
assert_kernel_only full_turn
assert_kernel_only sharp
assert_kernel_only arbitrary_size
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
