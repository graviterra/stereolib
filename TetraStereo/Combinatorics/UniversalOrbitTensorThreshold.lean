import TetraStereo.Combinatorics.UniversalOrbitTensorOpen
import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonRational

/-!
# Holding rank and deterministic memory fixed while changing the cover number

For positive width, changing whether the band includes its boundary
changes the smallest number of overlapping rectangles from countable
to continuum. Both rank and deterministic memory remain continuum.
The change uses exactly the same real left and right input spaces.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal

def Exact {T : Type} (S : Input → ℝ → Prop) (A : T → Set Input) (B : T → Set ℝ) :=
  ∀ u v, (∃ t, u ∈ A t ∧ v ∈ B t) ↔ S u v

def Minimum (S : Input → ℝ → Prop) (c : Cardinal) :=
  (∃ (T : Type) (A : T → Set Input) (B : T → Set ℝ), #T = c ∧ Exact S A B) ∧
    ∀ {T : Type} (A : T → Set Input) (B : T → Set ℝ), Exact S A B → c ≤ #T

def ClosedTest (lo hi : ℚ) (i : Input) (v : ℝ) := relation lo hi true i (atValue v)

variable {lo hi : ℚ} (h : Window lo hi)
include h

theorem Window.closed_minimum : Minimum (ClosedTest lo hi) 𝔠 := by
  constructor
  · refine ⟨Input,fun i => {i},fun i => {y | ClosedTest lo hi i y},interval_card,?_⟩
    intro i v
    simp
  intro T A B valid
  apply h.cover_lower true (fun t => atValue ∘ Subtype.val '' A t)
    (fun t => {y | y () ∈ B t})
  intro x hx y
  let i : Input := ⟨_,(left_iff _).mp hx⟩
  have e : x = atValue i.val := by funext j; cases j; rfl
  have d : atValue (y ()) = y := by funext j; cases j; rfl
  have f : y ∈ future (R lo hi true) x ↔ ClosedTest lo hi i (y ()) := by
    unfold ClosedTest relation
    rw [d,e]
  rw [f,← valid]
  constructor
  · rintro ⟨t,⟨j,hj,g⟩,r⟩
    have eq : j = i := Subtype.ext (congrFun g ())
    exact ⟨t,eq ▸ hj,r⟩
  rintro ⟨t,ht,r⟩
  exact ⟨t,⟨i,ht,e.symm⟩,r⟩

variable (gap : lo < hi)
include gap

theorem Window.strict_minimum : Minimum (Strict lo hi) ℵ₀ := by
  classical
  have lower {T : Type} (A : T → Set Input) (B : T → Set ℝ) (ok : Exact (Strict lo hi) A B) :
      ℵ₀ ≤ #T := by
    by_contra! small
    haveI : Finite T := lt_aleph0_iff_finite.mp small
    let code : Input → Set T := fun i => {t | i ∈ A t}
    have inj : Function.Injective code := by
      intro i j e
      apply h.dense_separates gap (strict_band lo hi) (denseRange_id)
      ext y
      rw [mem_setOf,mem_setOf,← ok i,← ok j]
      exact exists_congr fun t => and_congr_left' (Set.ext_iff.mp e t)
    have bound : #Input ≤ ℵ₀ := (mk_le_of_injective inj).trans mk_le_aleph0
    exact aleph0_lt_continuum.not_ge (interval_card.symm.le.trans bound)
  obtain ⟨T,c,A,B,ok⟩ := strict_cover lo hi true
  let A' := fun t => {i : Input | i.val ∈ A t}
  have good : Exact (Strict lo hi) A' B := by
    intro i v
    simpa only [A',mem_setOf,strict,true_implies,Strict] using ok i.val v
  exact ⟨⟨T,A',B,le_antisymm mk_le_aleph0 (lower _ _ good),good⟩,fun A B => lower A B⟩

def AtCapacity (K : Type) [Field K] (S : Input → ℝ → Prop) :=
  #(range fun i => {v | S i v}) = 𝔠 ∧
  Module.rank K (Submodule.span K (range fun i => incidence S K i)) = 𝔠 ∧
  Module.rank K (Submodule.span K (range fun i => incidence (fun i (q : ℚ) => S i q) K i)) = 𝔠

theorem Window.transition (K : Type) [Field K] :
    (AtCapacity K (Strict lo hi) ∧ Minimum (Strict lo hi) ℵ₀) ∧
    (AtCapacity K (ClosedTest lo hi) ∧ Minimum (ClosedTest lo hi) 𝔠) := by
  have both {S : Input → ℝ → Prop} (b : Band lo hi S) : AtCapacity K S := by
    refine ⟨?_,h.dense_rank gap b denseRange_id K,h.rational_rank gap b K⟩
    have c : #Input = 𝔠 := interval_card
    simpa only [id_eq,lift_id,c] using mk_range_eq_of_injective (h.dense_separates gap b denseRange_id)
  exact ⟨⟨both (strict_band ..),h.strict_minimum gap⟩,both (weak_band _ _ true),h.closed_minimum⟩

assert_kernel_only Window.closed_minimum
assert_kernel_only Window.strict_minimum
assert_kernel_only Window.transition
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
