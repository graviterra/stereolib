import TetraStereo.Combinatorics.UniversalStereoErasure
import TetraStereo.Combinatorics.UniversalStereoExample

/-!
# One measurement, two different erasure decisions

On the same four-site geometry, the squared ligand separation cannot be
decoupled from the Z question. It can be decoupled from a question already
forced by the bond constraints. Even then it still matters for rejection.
The proofs evaluate the decision by its specification over real placements.
-/

set_option autoImplicit false
namespace TetraStereo.Combinatorics.UniversalStereo.Forgetting.Example

open scoped InnerProductSpace
open HexagonStrip Universal UniversalCarbon Universal.Choice.Orbit.Cut
open TetraStereo.Combinatorics.UniversalStereo.Example

abbrev Sensors := Unit ⊕ Empty

def instanceFor (c : Constraint Atom) : Request Atom Sensors Unit where
  base := shape
  measure := .eq (.var (.inr (.inl ())))
    ((sqExpr (minus (position 0) (position 3))).rename Sum.inl)
  asks := fun _ => [c]

noncomputable def measure (p : Atom → V) : Unit → ℝ := fun _ => ‖p 0 - p 3‖ ^ 2

theorem reading (c : Constraint Atom) (p : Atom → V) (z : Unit → ℝ) (y : Empty → ℝ) :
    (instanceFor c).measure.Holds (Sum.elim (encode p) (Sum.elim z y)) ↔
      z () = measure p () := by
  simp only [instanceFor, Formula.Holds, Expr.eval, Expr.eval_rename, eval_sqExpr, realize_minus]
  change _ ↔ _ = ‖p 0 - p 3‖ ^ 2
  rfl

theorem yes (c : Constraint Atom) (p : Atom → V) :
    Outcome (instanceFor c) p (some ()) ↔ c.Holds p := by
  simp [Outcome, Matches, instanceFor]

def code (c : Constraint Atom) :=
  table atoms (names [()] ([] : List Empty)) [()] (instanceFor c)

private theorem hi : ∀ i, i ∈ atoms := List.mem_finRange
private theorem hz : ∀ i : Unit, i ∈ [()] := by simp
private theorem hy : ∀ j : Empty, j ∈ ([] : List Empty) := fun j => nomatch j

private theorem witnesses :
    (∃ p, Realizes shape p ∧ cis.Holds p) ∧ (∃ q, Realizes shape q ∧ gap.Holds q) := by
  have h := common_realization_failure
  have split (c : Constraint Atom) (hc : solve atoms (c :: shape) = true) :
      ∃ p, Realizes shape p ∧ c.Holds p := by
    obtain ⟨p, h1, h2⟩ := (solve_iff _ _ hi).mp hc
    have pair := List.forall_mem_cons.mp h2
    exact ⟨p, ⟨h1, pair.2⟩, pair.1⟩
  exact ⟨split _ h.1, split _ h.2.1⟩

theorem separation_matters : safe [()] [] (menu [()]) (code cis) = false := by
  rw [← Bool.not_eq_true, code, common_iff hi hz hy hz]
  intro h
  obtain ⟨⟨p, hp, cp⟩, q, hq, gq⟩ := witnesses
  let y : Empty → ℝ := fun _ => 0
  obtain ⟨r, hr, er, cr⟩ := h (some ()) (measure q) y
    ⟨q, hq, (reading _ _ _ _).mpr rfl⟩
    ⟨measure p, p, hp, (reading _ _ _ _).mpr rfl, (yes _ _).mpr cp⟩
  have e := (reading _ _ _ _).mp er
  have dist : ‖q 0 - q 3‖ = ‖r 0 - r 3‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have gr : gap.Holds r := by
    simp only [gap, Constraint.Holds, ← dist]
    exact gq
  exact incompatible r ⟨hr.1, List.forall_mem_cons.mpr
    ⟨(yes _ _).mp cr, List.forall_mem_cons.mpr ⟨gr, hr.2⟩⟩⟩

def bond : Constraint Atom := .bond 2 1 (.exactly (4/5))

private theorem forced {p : Atom → V} (h : Realizes shape p) :
    Matches (instanceFor bond) p () :=
  (yes bond p).mpr (h.2 bond List.mem_cons_self)

/-- The two fixed axial projections and axis length already force a lower
bound. Even a positive squared reading such as 1 can be rejected. -/
theorem separation_lower_bound {p : Atom → V} (h : Realizes shape p) :
    2 ≤ ‖p 0 - p 3‖ := by
  have hs := h.2
  simp only [shape, List.forall_mem_cons] at hs
  obtain ⟨hu, _, _, hl, hr, _⟩ := hs
  norm_num [Constraint.Holds] at hu hl hr
  rw [← neg_sub, inner_neg_left] at hr
  have e : ⟪p 2 - p 1, p 3 - p 0⟫_ℝ = 8 / 5 := by
    rw [show p 3 - p 0 = (p 2 - p 1) + (p 3 - p 2) - (p 0 - p 1) by abel,
      inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hu]
    linarith only [hl, hr]
  have bound := real_inner_le_norm (p 2 - p 1) (p 3 - p 0)
  rw [e, hu, norm_sub_rev (p 3)] at bound
  linarith only [bound]

/-- The very same retained measurement can now serve solely as a feasibility mask. -/
theorem mask_only :
    safe [()] [] (menu [()]) (code bond) = true ∧
    erase [()] [] (menu [()]) (code bond) = false := by
  rw [code, common_iff hi hz hy hz, ← Bool.not_eq_true, forget_iff hi hz hy hz]
  constructor
  · rintro (_ | ⟨⟩) z y ⟨p,hp,ep⟩ ⟨_,q,hq,_,cq⟩
    · exact (cq ⟨(), forced hq⟩).elim
    exact ⟨p,hp,ep,forced hp⟩
  intro h
  obtain ⟨p,hp,_⟩ := witnesses.1
  obtain ⟨q,hq,e,_⟩ := (h (some ()) (measure p) (fun _ => 1) (fun _ => 0)).mp
    ⟨p,hp,(reading _ _ _ _).mpr rfl,forced hp⟩
  have bad : (1:ℝ) = ‖q 0 - q 3‖ ^ 2 := (reading _ _ _ _).mp e
  nlinarith only [bad, separation_lower_bound hq]

assert_kernel_only reading
assert_kernel_only yes
assert_kernel_only separation_matters
assert_kernel_only separation_lower_bound
assert_kernel_only mask_only

end TetraStereo.Combinatorics.UniversalStereo.Forgetting.Example
