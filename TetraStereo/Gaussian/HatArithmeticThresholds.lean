import TetraStereo.Gaussian.HatArithmeticHeight
import TetraStereo.Gaussian.HatArithmeticEntropy

/-!
# Graviterra — the two unary cuts at each positive height

A nonempty unary predicate invariant under every center-linear
endomorphism is automatically additive. It is a strict or weak cut
of scalar height, without any a priori regularity hypothesis.
Entropy closure fills precisely the boundary level of a strict cut.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set
attribute [local instance] Entropy.metric

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

local instance (priority := high) scalarModule : Module (Center S) (Space S) := action S

def weak (S : System) [Module ℚ (Space S)] (r : ℝ) : Set (Unit → Space S) :=
  {x | height (x ()) ≤ r}

def strict (S : System) [Module ℚ (Space S)] (r : ℝ) : Set (Unit → Space S) :=
  {x | height (x ()) < r}

include d hn

theorem unary_cuts {P : Set (Space S)} (hne : P.Nonempty) (hp : LinearInvariant P) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ((∀ x, x ∈ P ↔ height x ≤ r) ∨ (0 < r ∧ ∀ x, x ∈ P ↔ height x < r)) := by
  let A := height '' P
  let r := sSup A
  have mono (x y : Space S) (hx : x ∈ P) (h : height y ≤ height x) : y ∈ P := by
    obtain ⟨T,rfl⟩ := (reachable d hn x y).mpr h
    exact hp T x hx
  have hi : ∀ t ∈ A, t ≤ 1 := by rintro _ ⟨x,_,rfl⟩; exact (heights d hn x).2
  have hb : BddAbove A := ⟨1,hi⟩
  have le (x) (hx : x ∈ P) : height x ≤ r := le_csSup hb ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := hne
  refine ⟨r,(heights d hn z).1.trans (le z hz),csSup_le ⟨_,z,hz,rfl⟩ hi,?_⟩
  by_cases h : r ∈ A
  · obtain ⟨x,hx,he⟩ := h
    exact Or.inl fun y => ⟨le y,fun e => mono x y hx (e.trans_eq he.symm)⟩
  have lt (x) (hx : x ∈ P) : height x < r :=
    lt_of_le_of_ne (le x hx) (fun e => h ⟨x,hx,e⟩)
  refine Or.inr ⟨(heights d hn z).1.trans_lt (lt z hz),fun y => ⟨lt y,?_⟩⟩
  intro e
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,z,hz,rfl⟩) e
  exact mono x y hx he.le

theorem weak_data {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ P : Label S Unit, hat P = weak S r ∧ dim P = r := by
  obtain ⟨a,ha⟩ := full_interval d hn r hr hr'
  obtain ⟨⟨P,hP⟩,hP'⟩ := (scalar_data d hn a).2
  refine ⟨P,?_,?_⟩
  · ext x
    rw [← un_equiv,hP]
    change a.val (x ()) = 0 ↔ height (x ()) ≤ r
    rw [test_height d hn,ha]
  rw [← weight_un,hP,hP',ha]

theorem height_sub (x y : Space S) : height (x-y) ≤ max (height x) (height y) := by
  let r := max (height x) (height y)
  obtain ⟨a,ha⟩ := full_interval d hn r ((heights d hn x).1.trans (le_max_left _ _))
    (max_le (heights d hn x).2 (heights d hn y).2)
  change height (x-y) ≤ r
  rw [← ha]
  apply (test_height d hn _ _).mp
  rw [map_sub,(test_height d hn x a).mpr ((le_max_left _ _).trans_eq ha.symm),
    (test_height d hn y a).mpr ((le_max_right _ _).trans_eq ha.symm),sub_self]

theorem zero_height : height (0 : Space S) = 0 := by
  have e := (test_height d hn 0 1).mp (map_zero _)
  exact le_antisymm (e.trans_eq (((valuation d hn).unit 1).mpr isUnit_one)) (heights d hn _).1

def strictGroup {r : ℝ} (hr : 0 < r) : AddSubgroup (Unit → Space S) where
  carrier := strict S r
  zero_mem' := (zero_height d hn).trans_lt hr
  add_mem' := by
    intro x y hx hy
    have h' := height_sub d hn (x ()) (0 - y ())
    rw [zero_sub,sub_neg_eq_add] at h'
    have hy' := height_sub d hn 0 (y ())
    rw [zero_height d hn,zero_sub] at hy'
    exact h'.trans_lt (max_lt hx (hy'.trans_lt (max_lt hr hy)))
  neg_mem' := by
    intro x hx
    have h := height_sub d hn 0 (x ())
    rw [zero_height d hn,zero_sub] at h
    exact h.trans_lt (max_lt hr hx)

theorem strict_invariant (r : ℝ) (T : Module.End (Center S) (Space S)) (x : Unit → Space S)
    (hx : x ∈ strict S r) : T ∘ x ∈ strict S r :=
  ((reachable d hn (x ()) (T (x ()))).mp ⟨T,rfl⟩).trans_lt hx

theorem strict_closure {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    closure (strict S r) = weak S r := by
  obtain ⟨P,hp,hd⟩ := weak_data d hn hr.le hr'
  have hs : strict S r ⊆ weak S r := fun x hx => (show height (x ()) < r from hx).le
  refine Set.Subset.antisymm (closure_minimal hs (by rw [← hp]; exact Entropy.closed P)) ?_
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let s := max 0 (r-ε/2)
  have hsv : s < r := max_lt hr (sub_lt_self _ (half_pos hε))
  obtain ⟨Q,hq,hd'⟩ := weak_data d hn (le_max_left _ _) (hsv.le.trans hr')
  have hi : hat Q ⊆ hat P := by
    rw [hp,hq]
    exact fun z hz => (show height (z ()) ≤ s from hz).trans hsv.le
  obtain ⟨y,hy,he⟩ := (Entropy.directed_distance P Q).1 x (hp.symm.subset hx)
  rw [inf_comm,← (hat_subset _ _).mp hi,hd,hd'] at he
  refine ⟨y,lt_of_le_of_lt (show height (y ()) ≤ s from hq.subset hy) hsv,?_⟩
  exact he.trans_lt (by linarith only [show r - ε/2 ≤ s from le_max_right _ _,hε])

theorem strict_not_named {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : ¬Named (strict S r) := by
  rintro ⟨P,hP⟩
  obtain ⟨x,hx,_⟩ := realize_height d hn hr.le hr'
  have he : weak S r = strict S r := by
    rw [← strict_closure d hn hr hr',← hP,(Entropy.closed P).closure_eq]
  exact hx.not_lt (show height (x ()) < r from he.subset (show x ∈ weak S r from hx.le))

#print axioms unary_cuts
#print axioms weak_data
#print axioms height_sub
#print axioms strictGroup
#print axioms strict_invariant
#print axioms strict_closure
#print axioms strict_not_named

end Graviterra.Hat.Arithmetic.Vectors
