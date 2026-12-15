import TetraStereo.Combinatorics.UniversalGaugeTripodPacking
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Exact coloring obstruction for assigning one named arm per tripod

Each site carries three interchangeable hydrogen labels. A single
permutation at each site must work on every incident edge. This is a test
of retaining names when comparing distances on a fixed point cloud.
Unrestricted placement is a different problem.

Every graph edge asks for the longer of the two possible squared readings.
Even restricting assignments to the cyclic shifts of each triple leaves
the same feasibility problem. The tolerance cutoff is exact.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip

abbrev Assignment (I : Type) := I → Equiv.Perm Color
abbrev Atom (I : Type) := I × Option Branch

variable {I : Type} {K : ℕ} {ρ ε : ℝ}

def chosen (σ : Assignment I) (i : I) := σ i 0

def cyclic (c : Color) : Equiv.Perm Color where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c

@[simp] theorem chosen_cyclic (c : I → Color) : chosen (cyclic ∘ c) = c := by
  funext i
  exact zero_add (c i)

def Coloring (E : I → I → Prop) (c : I → Color) := ∀ i j, E i j → c i ≠ c j

def Colorable (E : I → I → Prop) := ∃ c, Coloring E c

/-- Squared distance reading with a single global tolerance. -/
def Match (E : I → I → Prop) (K : ℕ) (ρ : ℝ) (level : I → ℕ)
    (σ : Assignment I) (ε : ℝ) :=
  ∀ i j, E i j →
    |‖tip K ρ (level i) (chosen σ i) - tip K ρ (level j) (chosen σ j)‖^2 -
      (base K (level i) (level j) + 8*ρ^2)| ≤ ε

theorem error_eq (K : ℕ) (ρ : ℝ) (i j : ℕ) (a b : Color) :
    |‖tip K ρ i a - tip K ρ j b‖^2 - (base K i j + 8*ρ^2)| =
      if a = b then 8*ρ^2 else 0 := by
  rw [reading,add_sub_add_left_eq_sub]
  split
  · rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  simp

theorem match_iff (E : I → I → Prop) (K : ℕ) (ρ : ℝ) (level : I → ℕ)
    (σ : Assignment I) (nonneg : 0 ≤ ε) :
    Match E K ρ level σ ε ↔ 8*ρ^2 ≤ ε ∨ Coloring E (chosen σ) := by
  simp only [Match,error_eq]
  by_cases wide : 8*ρ^2 ≤ ε
  · exact iff_of_true (fun _ _ _ => by split <;> assumption) (.inl wide)
  rw [or_iff_right wide]
  constructor
  · intro h i j e eq
    exact wide (by simpa only [if_pos eq] using h i j e)
  intro h i j e
  rwa [if_neg (h i j e)]

theorem cyclic_iff (E : I → I → Prop) (K : ℕ) (ρ : ℝ) (level : I → ℕ)
    (nonneg : 0 ≤ ε) :
    (∃ c, Match E K ρ level (cyclic ∘ c) ε) ↔ 8*ρ^2 ≤ ε ∨ Colorable E := by
  simp only [match_iff _ _ _ _ _ nonneg,chosen_cyclic,Colorable]
  rw [exists_or,exists_const]

theorem feasible_iff (E : I → I → Prop) (K : ℕ) (ρ : ℝ) (level : I → ℕ)
    (nonneg : 0 ≤ ε) :
    (∃ σ, Match E K ρ level σ ε) ↔ 8*ρ^2 ≤ ε ∨ Colorable E := by
  constructor
  · rintro ⟨σ,h⟩
    exact ((match_iff _ _ _ _ _ nonneg).mp h).imp_right (fun t => ⟨chosen σ,t⟩)
  intro h
  obtain ⟨c,p⟩ := (cyclic_iff E K ρ level nonneg).mpr h
  exact ⟨_,p⟩

/-- Each local permutation extends to a permutation of all atom labels
fixing every center and parent. -/
def retag (σ : Assignment I) : Equiv.Perm (Atom I) where
  toFun a := (a.1, (σ a.1).optionCongr.optionCongr a.2)
  invFun a := (a.1, (σ a.1).optionCongr.optionCongr.symm a.2)
  left_inv a := by simp only [Equiv.symm_apply_apply]
  right_inv a := by simp only [Equiv.apply_symm_apply]

noncomputable def assigned (K : ℕ) (ρ : ℝ) (level : I → ℕ) (σ : Assignment I) (a : Atom I) :=
  position K ρ (level (retag σ a).1, (retag σ a).2)

theorem assigned_injective (hk : 0 < K) (h : ρ ∈ Set.Ioc (0:ℝ) 1)
    {level : I → ℕ} (distinct : Function.Injective level) (σ : Assignment I) :
    Function.Injective (assigned K ρ level σ) := by
  intro x y eq
  obtain ⟨u,v⟩ := Prod.mk.inj (position_injective hk h eq)
  exact (retag σ).injective (Prod.ext (distinct u) v)

def named (i : I) : Atom I := (i,some (some 0))

theorem assigned_named (K : ℕ) (ρ : ℝ) (level : I → ℕ) (σ : Assignment I) (i : I) :
    assigned K ρ level σ (named i) = tip K ρ (level i) (chosen σ i) := rfl

/-- The longer squared distance is rational for rational bond ratios. -/
def target (K i j : ℕ) (q : ℚ) : ℚ := 3 * (4*K*((i:ℚ)-j))^2 + 8*q^2

theorem target_cast (K i j : ℕ) (q : ℚ) :
    (target K i j q : ℝ) = base K i j + 8*(q:ℝ)^2 := by
  unfold target base
  push_cast
  rfl

/-- A self-dot of the displacement records a squared length in the
existing rational constraint language. -/
def request (K : ℕ) (q : ℚ) (level : I → ℕ) (e : I × I) : Constraint (Atom I) :=
  .dot (named e.1) (named e.2) (named e.1) (.exactly (target K (level e.1) (level e.2) q))

theorem request_iff (K : ℕ) {q : ℚ} (positive : 0 < (q:ℝ))
    (level : I → ℕ) (σ : Assignment I) (i j : I) :
    (request K q level (i,j)).Holds (assigned K q level σ) ↔ chosen σ i ≠ chosen σ j := by
  simp only [request,Constraint.Holds,assigned_named,real_inner_self_eq_norm_sq,Band.exactly_iff,
    target_cast,reading,add_right_inj]
  split
  · exact iff_of_false (ne_of_lt (by positivity)) (not_not.mpr ‹_›)
  exact iff_of_true rfl ‹_›

def relation (edges : List (I × I)) (i j : I) := (i,j) ∈ edges

theorem realizes_iff (hk : 0 < K) {q : ℚ} (h : (q:ℝ) ∈ Set.Ioc (0:ℝ) 1)
    {level : I → ℕ} (distinct : Function.Injective level) (edges : List (I × I))
    (σ : Assignment I) :
    Realizes (edges.map (request K q level)) (assigned K q level σ) ↔
      Coloring (relation edges) (chosen σ) := by
  rw [Realizes,and_iff_right (assigned_injective hk h distinct σ)]
  simp only [List.forall_mem_map,Prod.forall,request_iff K h.1,Coloring,relation]

theorem requests_iff (hk : 0 < K) {q : ℚ} (h : (q:ℝ) ∈ Set.Ioc (0:ℝ) 1)
    {level : I → ℕ} (distinct : Function.Injective level) (edges : List (I × I)) :
    (∃ σ, Realizes (edges.map (request K q level)) (assigned K q level σ)) ↔
      Colorable (relation edges) := by
  simp only [realizes_iff hk h distinct]
  constructor
  · exact fun ⟨σ,p⟩ => ⟨chosen σ,p⟩
  exact fun ⟨c,p⟩ => ⟨cyclic ∘ c,by rwa [chosen_cyclic]⟩

assert_kernel_only error_eq
assert_kernel_only match_iff
assert_kernel_only cyclic_iff
assert_kernel_only feasible_iff
assert_kernel_only assigned_injective
assert_kernel_only request_iff
assert_kernel_only realizes_iff
assert_kernel_only requests_iff
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
