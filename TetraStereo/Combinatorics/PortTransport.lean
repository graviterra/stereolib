import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Choose
import TetraStereo.KernelOnly

/-! # Transport of ordered ports between moving sites

A left action carries the ports at `x` to those at `g • x`. Composition
therefore evaluates the second factor at the source and the first at the
intermediate site. Signs are the two units of the integers.

One stabilizer character per orbit determines the sign transport up to
independent local changes of order. No finiteness or faithfulness is required.
These are statements about actions on ports. Realization by automorphisms
of a connected carbon graph is a separate problem.
-/

namespace TetraStereo.Combinatorics.PortTransport

variable {G X A : Type*} [Group G] [MulAction G X] [Group A]

/-- Composition in fixed local orders, with source site as second argument. -/
def Cocycle (c : G → X → A) : Prop :=
  ∀ g h x, c (g * h) x = c g (h • x) * c h x

theorem Cocycle.one {c : G → X → A} (hc : Cocycle c) (x : X) : c 1 x = 1 := by
  have h := hc 1 1 x
  rw [one_mul, one_smul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

/-- On loops at one site the composition law is an ordinary homomorphism. -/
def Cocycle.atSite {c : G → X → A} (hc : Cocycle c) (x : X) :
    MulAction.stabilizer G x →* A where
  toFun g := c g x
  map_one' := hc.one x
  map_mul' g h := by
    change c (g.val * h.val) x = c g.val x * c h.val x
    rw [hc, MulAction.mem_stabilizer_iff.mp h.property]

/-- An orbit representative and a chosen route to each site. -/
structure Routes (G X : Type*) [Group G] [MulAction G X] where
  base : X → X
  invariant : ∀ g : G, ∀ x, base (g • x) = base x
  move : X → G
  arrive : ∀ x, move x • base x = x
  normalized : ∀ x, base x = x → move x = 1

/-- An arbitrary set meeting every orbit suffices for choosing routes. -/
theorem exists_routes (R : Set X) (cover : ∀ x, ∃ r ∈ R, ∃ g : G, g • r = x) :
    ∃ t : Routes G X, ∀ x, t.base x ∈ R := by
  have reps (q : MulAction.orbitRel.Quotient G X) :
      ∃ r ∈ R, q = Quotient.mk (MulAction.orbitRel G X) r := by
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨r, hr, g, hg⟩ := cover x
      exact ⟨r, hr, Quotient.sound (show MulAction.orbitRel G X x r from ⟨g, hg⟩)⟩
  choose rep mem eq using reps
  let base x := rep (Quotient.mk (MulAction.orbitRel G X) x)
  have inv (g : G) (x : X) : base (g • x) = base x :=
    congrArg rep (Quotient.sound (show MulAction.orbitRel G X (g • x) x from ⟨g, rfl⟩))
  have routes (x : X) : ∃ g : G, g • base x = x ∧ (base x = x → g = 1) := by
    by_cases h : base x = x
    · exact ⟨1, by rw [one_smul, h], fun _ => rfl⟩
    have hx : MulAction.orbitRel G X x (base x) := Quotient.exact (eq (Quotient.mk _ x))
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, hg, fun e => (h e).elim⟩
  choose move arrive norm using routes
  exact ⟨⟨base, inv, move, arrive, norm⟩, fun x => mem (Quotient.mk _ x)⟩

namespace Routes

variable (t : Routes G X)

/-- Travel to the source, apply the action, return along the target route. -/
def loop (g : G) (x : X) : G := (t.move (g • x))⁻¹ * (g * t.move x)

theorem loop_fixes (g : G) (x : X) : t.loop g x • t.base x = t.base x := by
  rw [loop, mul_smul, mul_smul, t.arrive, inv_smul_eq_iff, ← t.invariant g x, t.arrive]

theorem loop_mul : Cocycle t.loop := by
  intro g h x
  simp only [loop, mul_smul, mul_assoc, mul_inv_cancel_left]

/-- The sign along a route, or more generally its transport in any group. -/
def frame (c : G → X → A) (x : X) : A := c (t.move x) (t.base x)

theorem factor {c : G → X → A} (hc : Cocycle c) (g : G) (x : X) :
    c g x * t.frame c x = t.frame c (g • x) * c (t.loop g x) (t.base x) := by
  have e : t.move (g • x) * t.loop g x = g * t.move x := mul_inv_cancel_left _ _
  have h := congrArg (fun a => c a (t.base x)) e
  change c (t.move (g • x) * t.loop g x) (t.base x) = c (g * t.move x) (t.base x) at h
  rw [hc, t.loop_fixes, hc, t.arrive] at h
  rw [frame, frame, t.invariant]
  exact h.symm

end Routes

/-- The two signs at the endpoints account for changing local orders.
It suffices to compare stabilizers on any set meeting each orbit. -/
theorem rephase_iff {c d : G → X → ℤˣ} (hc : Cocycle c) (hd : Cocycle d)
    (R : Set X) (cover : ∀ x, ∃ r ∈ R, ∃ g : G, g • r = x) :
    (∃ b : X → ℤˣ, ∀ g x, d g x * b x = b (g • x) * c g x) ↔
      ∀ r ∈ R, ∀ g : G, g • r = r → c g r = d g r := by
  constructor
  · rintro ⟨b, hb⟩ r _ g hg
    have h := hb g r
    rw [hg, mul_comm (b r)] at h
    exact mul_right_cancel h.symm
  · intro agree
    obtain ⟨t, ht⟩ := exists_routes R cover
    refine ⟨fun x => t.frame d x / t.frame c x, ?_⟩
    intro g x
    rw [← mul_div_assoc, t.factor hd, ← agree _ (ht x) _ (t.loop_fixes g x),
      ← div_eq_iff_eq_mul, div_div, mul_comm (t.frame c x), t.factor hc,
      mul_div_mul_right_eq_div]

abbrev Ports := Equiv.Perm (Fin 3)

/-- Leave the third port fixed and exchange the first two for negative sign. -/
def swapFor : ℤˣ →* Ports where
  toFun s := if s = 1 then 1 else Equiv.swap 0 1
  map_one' := if_pos rfl
  map_mul' s t := by
    have neg : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [neg, Equiv.swap_mul_self]

theorem sign_swapFor (s : ℤˣ) : Equiv.Perm.sign (swapFor s) = s := by
  rcases Int.units_eq_one_or s with rfl | h
  · rw [map_one, map_one]
  · have neg : (-1 : ℤˣ) ≠ 1 := by decide
    have e : swapFor (-1) = Equiv.swap 0 1 := if_neg (t := (1 : Ports)) neg
    rw [h, e, Equiv.Perm.sign_swap (by decide)]

/-- The induced sign transport from three ordered carbon neighbours. -/
def parity (p : G → X → Ports) (g : G) (x : X) : ℤˣ := Equiv.Perm.sign (p g x)

theorem parity_cocycle {p : G → X → Ports} (hp : Cocycle p) : Cocycle (parity p) := by
  intro g h x
  rw [parity, hp, map_mul]
  rfl

/-- Without further kernel restrictions a single transposition suffices. -/
theorem swap_lift {d : G → X → ℤˣ} (hd : Cocycle d) :
    Cocycle (fun g x => swapFor (d g x)) ∧ parity (fun g x => swapFor (d g x)) = d := by
  constructor
  · intro g h x
    exact (congrArg swapFor (hd g h x)).trans (map_mul swapFor _ _)
  · funext g x
    exact sign_swapFor _

/-- Reorder the ports independently at the target and source. -/
def reorder (p : G → X → Ports) (a : X → Ports) (g : G) (x : X) : Ports :=
  a (g • x) * p g x * (a x)⁻¹

theorem reorder_cocycle {p : G → X → Ports} (hp : Cocycle p) (a : X → Ports) :
    Cocycle (reorder p a) := by
  intro g h x
  simp only [reorder, hp g h x, mul_smul, mul_assoc, inv_mul_cancel_left]

/-- Every permitted sign change really is a change of the three port orders. -/
theorem reorder_iff {p : G → X → Ports} (hp : Cocycle p)
    {d : G → X → ℤˣ} (hd : Cocycle d)
    (R : Set X) (cover : ∀ x, ∃ r ∈ R, ∃ g : G, g • r = x) :
    (∃ a : X → Ports, parity (reorder p a) = d) ↔
      ∀ r ∈ R, ∀ g : G, g • r = r → parity p g r = d g r := by
  rw [← rephase_iff (parity_cocycle hp) hd R cover]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun x => Equiv.Perm.sign (a x), ?_⟩
    intro g x
    rw [parity, reorder, map_mul, map_mul, map_inv, inv_mul_cancel_right, parity]
  · rintro ⟨b, hb⟩
    refine ⟨fun x => swapFor (b x), ?_⟩
    funext g x
    rw [parity, reorder, map_mul, map_mul, map_inv, sign_swapFor, sign_swapFor,
      ← show d g x * b x = b (g • x) * Equiv.Perm.sign (p g x) from hb g x,
      mul_inv_cancel_right]

namespace Routes

variable (t : Routes G X)

theorem base_base (x : X) : t.base (t.base x) = t.base x := by
  have h := t.invariant (t.move x) (t.base x)
  rw [t.arrive] at h
  exact h.symm

/-- Extend chosen stabilizer actions at the representatives to transport
between all sites. The resulting signs agree exactly with the specified
cocycle. At each representative even the full port action is unchanged. -/
theorem extend_ports {d : G → X → ℤˣ} (hd : Cocycle d)
    (ρ : ∀ r : X, t.base r = r → (MulAction.stabilizer G r →* Ports))
    (compatible : ∀ r hr (h : MulAction.stabilizer G r),
      Equiv.Perm.sign (ρ r hr h) = d h r) :
    ∃ p : G → X → Ports, Cocycle p ∧ parity p = d ∧
      ∀ r hr (h : MulAction.stabilizer G r), p h r = ρ r hr h := by
  classical
  -- Only evaluate the local homomorphisms on loops at representatives.
  let localMap (r : X) (g : G) : Ports :=
    if h : t.base r = r ∧ g • r = r then ρ r h.1 ⟨g, h.2⟩ else 1
  have eval (r : X) (hr : t.base r = r) (g : G) (hg : g • r = r) :
      localMap r g = ρ r hr ⟨g, hg⟩ := dif_pos ⟨hr, hg⟩
  let q (g : G) (x : X) := localMap (t.base x) (t.loop g x)
  have hq : Cocycle q := by
    intro g h x
    have l := t.loop_fixes g (h • x)
    rw [t.invariant] at l
    have m := t.loop_fixes h x
    have lm : (t.loop g (h • x) * t.loop h x) • t.base x = t.base x := by
      rw [mul_smul, m, l]
    unfold q
    rw [t.loop_mul, t.invariant, eval _ (t.base_base x) _ lm,
      eval _ (t.base_base x) _ l, eval _ (t.base_base x) _ m]
    exact map_mul (ρ _ (t.base_base x)) ⟨_, l⟩ ⟨_, m⟩
  let a (x : X) := swapFor (t.frame d x)
  have ha (x : X) : Equiv.Perm.sign (a x) = t.frame d x := sign_swapFor _
  have norm (x : X) (hx : t.base x = x) : a x = 1 := by
    unfold a frame
    rw [t.normalized x hx, hd.one, map_one]
  refine ⟨reorder q a, reorder_cocycle hq a, ?_, ?_⟩
  · funext g x
    have sign_q : Equiv.Perm.sign (q g x) = d (t.loop g x) (t.base x) := by
      unfold q
      rw [eval _ (t.base_base x) _ (t.loop_fixes g x), compatible]
    rw [parity, reorder, map_mul, map_mul, map_inv, sign_q, ha, ha,
      ← t.factor hd, mul_inv_cancel_right]
  · intro r hr h
    have fix : (h : G) • r = r := h.property
    have e : t.loop h r = (h : G) := by
      rw [loop, fix, t.normalized r hr, inv_one, one_mul, mul_one]
    unfold reorder q
    rw [fix, norm r hr, inv_one, one_mul, mul_one, hr, e, eval _ hr _ fix]

end Routes

assert_kernel_only TetraStereo.Combinatorics.PortTransport.Cocycle.atSite
assert_kernel_only TetraStereo.Combinatorics.PortTransport.exists_routes
assert_kernel_only TetraStereo.Combinatorics.PortTransport.Routes.factor
assert_kernel_only TetraStereo.Combinatorics.PortTransport.rephase_iff
assert_kernel_only TetraStereo.Combinatorics.PortTransport.parity_cocycle
assert_kernel_only TetraStereo.Combinatorics.PortTransport.swap_lift
assert_kernel_only TetraStereo.Combinatorics.PortTransport.reorder_cocycle
assert_kernel_only TetraStereo.Combinatorics.PortTransport.reorder_iff
assert_kernel_only TetraStereo.Combinatorics.PortTransport.Routes.extend_ports

end TetraStereo.Combinatorics.PortTransport
