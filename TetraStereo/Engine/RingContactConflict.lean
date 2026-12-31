import TetraStereo.Engine.RingStrychnine
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Maximum agreement of a panel of distance bands

A single gain times a normalized five-record distribution gives nonnegative
masses. A band's two coefficients are ((d-e)/r)^6 and ((d+e)/r)^6.
The weighted sums must bracket 1. Each contradiction is a nonnegative
combination of the inequalities. A tree covers sets of rejected contacts.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactConflict
open RingStrychnine RingGeometryScreen RingProtonSignal

structure Mass where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ

def Valid (w : Mass) : Prop :=
  0 ≤ w.x ∧ 0 ≤ w.y ∧ 0 ≤ w.z ∧ 0 ≤ w.u ∧ 0 ≤ w.v

structure Form where
  c : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  u : ℚ
  v : ℚ

noncomputable def value (w : Mass) (f : Form) : ℝ :=
  f.c + f.x*w.x + f.y*w.y + f.z*w.z + f.u*w.u + f.v*w.v

def zero : Form := ⟨0,0,0,0,0,0⟩
def add (k : ℚ) (f g : Form) : Form :=
  ⟨k*f.c+g.c,k*f.x+g.x,k*f.y+g.y,k*f.z+g.z,k*f.u+g.u,k*f.v+g.v⟩

theorem eval_add (w : Mass) (k : ℚ) (f g : Form) :
    value w (add k f g) = k * value w f + value w g := by
  simp only [value, add, Rat.cast_add, Rat.cast_mul]
  ring

def nonpos (f : Form) : Bool :=
  decide (f.c ≤ 0 ∧ f.x ≤ 0 ∧ f.y ≤ 0 ∧ f.z ≤ 0 ∧ f.u ≤ 0 ∧ f.v ≤ 0)

theorem eval_bound {w : Mass} (hw : Valid w) {f : Form} (h : nonpos f) :
    value w f ≤ (f.c : ℝ) := by
  unfold nonpos at h
  obtain ⟨_,b,c,d,e,g⟩ := of_decide_eq_true h
  obtain ⟨x,y,z,u,v⟩ := hw
  have t (q : ℚ) (r : ℝ) (hq : q ≤ 0) (hr : 0 ≤ r) : (q : ℝ)*r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hq) hr
  unfold value
  linarith only [t _ _ b x,t _ _ c y,t _ _ d z,t _ _ e u,t _ _ g v]

structure Band where
  i : Nat
  j : Nat
  center : Nat
  delta : Nat

/-- Distances in the table are in thousandths of an angstrom.
Coordinate units are millionths of an angstrom. -/
def row (b : Band) (upper : Bool) : Form :=
  let d := if upper then b.center + b.delta else b.center - b.delta
  let s : ℚ := if upper then 1 else -1
  let q := fun g => s * ((d * 1000 : Nat) : ℚ)^6 / (d2 g b.i b.j : ℚ)^3
  ⟨-s,q k1,q k3,q major,q k2,q minor⟩

abbrev Panel := Nat → Bool → Form

def fits (p : Panel) (w : Mass) (i : Nat) : Prop :=
  ∀ t, 0 ≤ value w (p i t)

noncomputable def rejected (p : Panel) (w : Mass) : Finset Nat := by
  classical
  exact (Finset.range 33).filter (fun i => ¬ fits p w i)

theorem mem_rej {p : Panel} {w : Mass} {i : Nat} :
    i ∈ rejected p w ↔ i < 33 ∧ ¬ fits p w i := by
  classical
  simp [rejected]

abbrev Term := Nat × Bool × Nat
abbrev Cut := List Term

def sum (p : Panel) : Cut → Form
  | [] => zero
  | (i,t,k)::c => add k (p i t) (sum p c)

theorem sum_ok {p : Panel} {w : Mass} {c : Cut}
    (h : ∀ a ∈ c, fits p w a.1) : 0 ≤ value w (sum p c) := by
  induction c with
  | nil => simp [sum,value,zero]
  | cons a c ih =>
    rcases a with ⟨i,t,k⟩
    rw [sum, eval_add]
    exact add_nonneg (mul_nonneg (by positivity) (h _ List.mem_cons_self t))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

inductive Tree where
  | done
  | split (i : Nat) (yes no : Tree)
  | force (i : Nat) (cut : Cut) (next : Tree)

def check (p : Panel) (allowed : List (List Nat)) :
    Tree → List Nat → List Nat → Bool
  | .done, _, bad =>
    decide (10 ≤ bad.toFinset.card ∧ (∀ i ∈ bad, i < 33)) &&
      (decide (10 < bad.toFinset.card) ||
        allowed.any (fun a => decide (a.toFinset = bad.toFinset)))
  | .split i yes no, g, b => check p allowed yes (i::g) b && check p allowed no g (i::b)
  | .force i cut next, g, b =>
    cut.all (fun a => decide (a.1 ∈ i::g)) && nonpos (sum p cut) &&
      decide ((sum p cut).c < 0) && check p allowed next g (i::b)

def Covers (allowed : List (List Nat)) (s : Finset Nat) : Prop :=
  10 ≤ s.card ∧ (s.card ≤ 10 → ∃ a ∈ allowed, a.toFinset = s)

theorem checked {p : Panel} {w : Mass} (hw : Valid w) {allowed : List (List Nat)}
    {tr : Tree} {g b : List Nat} (ok : check p allowed tr g b)
    (good : ∀ i ∈ g, fits p w i) (bad : ∀ i ∈ b, ¬ fits p w i) :
    Covers allowed (rejected p w) := by
  classical
  induction tr generalizing g b with
  | done =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.any_eq_true] at ok
    obtain ⟨⟨n,r⟩,e⟩ := ok
    have sub : b.toFinset ⊆ rejected p w := by
      intro i h
      have m := List.mem_toFinset.mp h
      exact mem_rej.mpr ⟨r i m,bad i m⟩
    have k := Finset.card_le_card sub
    refine ⟨n.trans k, fun h => ?_⟩
    rcases e with t | ⟨a,m,eq⟩
    · exact (t.not_ge (k.trans h)).elim
    · exact ⟨a,m,eq.trans (Finset.eq_of_subset_of_card_le sub (h.trans n))⟩
  | split i yes no ih jh =>
    rw [check,Bool.and_eq_true] at ok
    by_cases h : fits p w i
    · exact ih ok.1 (List.forall_mem_cons.mpr ⟨h,good⟩) bad
    · exact jh ok.2 good (List.forall_mem_cons.mpr ⟨h,bad⟩)
  | force i cut next ih =>
    simp only [check,Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨inG,v⟩,c⟩,nx⟩ := ok
    refine ih nx good (List.forall_mem_cons.mpr ⟨?_,bad⟩)
    intro f
    have all : ∀ j ∈ i::g, fits p w j := List.forall_mem_cons.mpr ⟨f,good⟩
    have h := sum_ok (p := p) (w := w) (c := cut) (fun a ha => all _ (inG a ha))
    have neg : ((sum p cut).c : ℝ) < 0 := by exact_mod_cast c
    exact neg.not_ge (h.trans (eval_bound hw v))

theorem certificate {p : Panel} {w : Mass} (hw : Valid w) {allowed : List (List Nat)}
    {tr : Tree} (ok : check p allowed tr [] []) :
    Covers allowed (rejected p w) :=
  checked hw ok (by simp) (by simp)

assert_kernel_only eval_add
assert_kernel_only eval_bound
assert_kernel_only mem_rej
assert_kernel_only sum_ok
assert_kernel_only checked
assert_kernel_only certificate
end TetraStereo.Engine.RingContactConflict
