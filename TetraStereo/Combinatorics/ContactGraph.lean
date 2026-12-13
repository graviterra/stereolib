import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.Combinatorics.ContactSpan

/-! # One signed equation for graph cuts

True encodes a negative sign. The edge word records which pairs disagree.
Rooted vertex potentials satisfy homogeneous linear equations with the
sign slots. Connectivity forces integrality, so parity recovers a cut.
-/

namespace TetraStereo.Combinatorics.ContactGraph

open ContactSpan
variable {V E : Type*}

def Adj (i j : E → V) (x y : V) : Prop :=
  ∃ e, (i e = x ∧ j e = y) ∨ (j e = x ∧ i e = y)

def Connected (i j : E → V) (r : V) : Prop :=
  ∀ v, Relation.ReflTransGen (Adj i j) r v

def Cut (i j : E → V) (r : V) (w : E → Bool) : Prop :=
  ∃ x : V → Bool, x r = false ∧ ∀ e, w e = (x (i e) ^^ x (j e))

def sign (b : Bool) : ℤ := if b then -1 else 1

def arms (d : E × Bool → Bool) (a : E × Bool) := sign (d a)

def report (d : E × Bool → Bool) (e : E) := d (e,false) ^^ d (e,true)

def Potential (i j : E → V) (r : V) (a : E) (z : E × Bool → ℝ) (p : V → ℝ) : Prop :=
  p r = 0 ∧ ∀ e, p (i e) + p (j e) = z (a,false) - (z (e,false) + z (e,true)) / 2

variable {i j : E → V} {r : V} {a : E} {d : E × Bool → Bool} {p : V → ℝ}

private def cost (a : E) (d : E × Bool → Bool) (e : E) : ℤ :=
  arms d (a,false) - (arms d (e,false) + arms d (e,true)) / 2

private theorem cast_half (b c : Bool) :
    ((sign b : ℝ) + (sign c : ℝ)) / 2 = (((sign b + sign c) / 2 : ℤ) : ℝ) := by
  cases b <;> cases c <;> norm_num [sign]

private theorem edge_cost (h : Potential i j r a (realLift arms d) p) (e : E) :
    p (i e) + p (j e) = (cost a d e : ℝ) := by
  rw [h.2 e]
  simp only [realLift,arms,cost,cast_half,Int.cast_sub]

/-- Every feasible real potential is integral, including along paths
that traverse edges in both directions. -/
theorem integral (reach : Connected i j r) (h : Potential i j r a (realLift arms d) p) :
    ∀ v, ∃ k : ℤ, p v = (k : ℝ) := by
  intro v
  have walk := reach v
  induction walk with
  | refl => exact ⟨0,by rw [h.1,Int.cast_zero]⟩
  | @tail b c _ edge ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨e,he⟩ := edge
    have sum : p b + p c = (cost a d e : ℝ) := by
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact edge_cost h e
      · rw [add_comm]; exact edge_cost h e
    exact ⟨cost a d e - k, by rw [Int.cast_sub, ← sum, hk, add_sub_cancel_left]⟩

private theorem parity : ∀ a b c : Bool,
    (sign a - (sign b + sign c) / 2) % 2 = if b ^^ c then 1 else 0 := by decide

private theorem mod_two (x y : ℤ) (b : Bool)
    (eq : (x+y) % 2 = if b then 1 else 0) :
    b = (decide (x % 2 = 1) ^^ decide (y % 2 = 1)) := by
  by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;>
    cases b <;> simp [hx,hy] at eq ⊢ <;> omega

theorem decoded_cut (reach : Connected i j r)
    (h : Potential i j r a (realLift arms d) p) : Cut i j r (report d) := by
  choose k hk using integral reach h
  have zero : k r = 0 := Int.cast_eq_zero (α := ℝ) |>.mp ((hk r).symm.trans h.1)
  refine ⟨fun v => decide (k v % 2 = 1), by simp [zero],fun e => ?_⟩
  have eq : k (i e) + k (j e) = cost a d e := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,← hk,← hk]
    exact edge_cost h e
  apply mod_two
  rw [eq]
  exact parity _ _ _

private def encode (i j : E → V) (x : V → Bool) (slot : E × Bool) :=
  let b := x (i slot.1)
  let c := x (j slot.1)
  if slot.2 then b || c else b && c

/-- Use cut bits themselves as potentials. On every root edge the
first sign is +1, since at least one endpoint has potential zero. -/
theorem potential_iff (reach : Connected i j r) (incident : i a = r ∨ j a = r) (w : E → Bool) :
    Cut i j r w ↔ ∃ d : E × Bool → Bool, report d = w ∧
      ∃ p, Potential i j r a (realLift arms d) p := by
  constructor
  · rintro ⟨x,hx,hw⟩
    let d := encode i j x
    have anchor : realLift arms d (a,false) = 1 := by
      rcases incident with ha | ha <;> simp [realLift,arms,sign,d,encode,ha,hx]
    refine ⟨d,?_,fun v => if x v then 1 else 0,by simp [hx],fun e => ?_⟩
    · funext e
      rw [hw e]
      cases hi : x (i e) <;> cases hj : x (j e) <;> simp [report,d,encode,hi,hj]
    · rw [anchor]
      cases hi : x (i e) <;> cases hj : x (j e) <;>
        norm_num [realLift,arms,d,encode,sign,hi,hj]
  · rintro ⟨d,rfl,p,h⟩
    exact decoded_cut reach h

private def feasible (i j : E → V) (r : V) (a : E) : Submodule ℝ (E × Bool → ℝ) where
  carrier := {z | ∃ p, Potential i j r a z p}
  zero_mem' := ⟨0, rfl, by intro e; simp⟩
  add_mem' := by
    rintro z z' ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    refine ⟨p+q, by simp [hp,hq], fun e => ?_⟩
    simp only [Pi.add_apply]
    rw [add_add_add_comm,he,hf]
    ring
  smul_mem' := by
    rintro c z ⟨p,hp,he⟩
    refine ⟨c • p,by simp [hp],fun e => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_add,he]
    ring

/-- One integer equation detects the projected potential space on
the entire finite sign cube. -/
theorem one_equation [Fintype E] (i j : E → V) (r : V) (a : E) :
    ∃ b : E × Bool → ℤ, ∀ d : E × Bool → Bool,
      (∑ s, arms d s * b s) = 0 ↔ ∃ p, Potential i j r a (realLift arms d) p := by
  let P := feasible i j r a
  let Bad := {d : E × Bool → Bool // realLift arms d ∉ P}
  have sub : Submodule.span ℝ (P : Set (E × Bool → ℝ)) ≤ P :=
    Submodule.span_le.mpr (fun _ hx => hx)
  obtain ⟨f,hf,avoid⟩ := (separate ℝ (P : Set (E × Bool → ℝ))
    (fun d : Bad => realLift arms d.val)).mpr (fun d h => d.property (sub h))
  obtain ⟨b,hb⟩ := integerize arms f
  refine ⟨b, fun d => ?_⟩
  rw [hb]
  exact ⟨fun h => by_contra fun bad => avoid ⟨d,bad⟩ h,fun h => hf _ h⟩

/-- A single fixed integer equation on two signs per edge realizes
exactly the cut words, for arbitrary edge multiplicities and loops. -/
theorem cut_closure [Fintype E] (reach : Connected i j r) (a : E)
    (incident : i a = r ∨ j a = r) :
    ∃ b : E × Bool → ℤ, ∀ w : E → Bool, Cut i j r w ↔
      ∃ d : E × Bool → Bool, report d = w ∧ (∑ s, arms d s * b s) = 0 := by
  obtain ⟨b,hb⟩ := one_equation i j r a
  refine ⟨b,fun w => ?_⟩
  simp only [hb]
  exact potential_iff reach incident w

assert_kernel_only TetraStereo.Combinatorics.ContactGraph.integral
assert_kernel_only TetraStereo.Combinatorics.ContactGraph.decoded_cut
assert_kernel_only TetraStereo.Combinatorics.ContactGraph.potential_iff
assert_kernel_only TetraStereo.Combinatorics.ContactGraph.one_equation
assert_kernel_only TetraStereo.Combinatorics.ContactGraph.cut_closure

end TetraStereo.Combinatorics.ContactGraph
