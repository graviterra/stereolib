import TetraStereo.Replication.SplitAmplify

/-!
# The exact lower bound, its priced version and bounded errors are equivalent
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]

theorem hits_budget {G : Graph I} {g : I → J → ℝ} (hg : Legal G g) (w : J → ℕ) :
    (∑ i, hits g w i) ≤ ∑ j, w j := by
  classical
  unfold hits
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ k, 0 < g k j
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single k, if_pos hk]
    · intro i _ e
      exact if_neg (fun hi => e (hg.single _ _ _ hi hk))
    · simp
  push Not at h
  simp [not_lt.mpr (h _)]

/-- Any ordinary violation produces arbitrarily large gaps. Every new
edge has the same weight, and all old edge weights stay fixed. -/
theorem cone_amplification (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) < ∑ i, paths G f i)
    (K : ℕ) (large : 2 * ((∑ j, w j) + 1) ≤ K) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G (fun _ => K)) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
        ∀ f : Option I → ℕ, Function.Injective f →
          (∑ j, v j) + K / 2 ≤ ∑ i, paths (apex G (fun _ => K)) f i := by
  obtain ⟨u,v,hu,hv,le⟩ := sink_table G (fun _ => K) g hg w hw
  refine ⟨u,v,hu,hv,fun f hf => ?_⟩
  rw [← mul_sum] at le
  have low := price_floor G (fun _ => 1) K ((∑ j, w j)+1) (by omega)
    (fun g hg => by simpa using bad g hg) f hf
  simp only [mul_one, Nat.mul_succ] at low
  have budget := Nat.mul_le_mul_left K (hits_budget hg w)
  omega

/-- Universal lower bound for every finite type of rivals and probes. -/
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

/-- Output prices and input demands are independent and can vary by row. -/
def PricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

def BoundedGaps : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J], ∃ L, ¬ Gap I J L

theorem OrderLower.bounded (h : OrderLower.{u,v}) : BoundedGaps.{u,v} := by
  intro I J _ _
  refine ⟨0,?_⟩
  rintro ⟨G,g,w,hg,hw,bad⟩
  obtain ⟨f,hf,le⟩ := h I J G g hg w hw
  exact (bad f hf).not_ge le

theorem BoundedGaps.priced (h : BoundedGaps.{u,v}) : PricedLower.{u,v} := by
  intro I J _ _ G r c g hg w hw
  obtain ⟨L,hL⟩ := h (Option (Option I)) (Option (Option J))
  by_contra! bad
  exact hL (demand_amplification G r c g hg w hw bad L)

theorem PricedLower.order (h : PricedLower.{u,v}) : OrderLower.{u,v} := by
  intro I J _ _ G g hg w hw
  obtain ⟨f,hf,le⟩ := h I J G (fun _ => 0) (fun _ => 1) g hg w (by simpa using hw)
  simp only [one_mul,loaded_zero] at le
  exact ⟨f,hf,le.trans (hits_budget hg w)⟩

theorem order_iff_priced : OrderLower.{u,v} ↔ PricedLower.{u,v} :=
  ⟨fun h => h.bounded.priced, PricedLower.order⟩

theorem order_iff_bounded : OrderLower.{u,v} ↔ BoundedGaps.{u,v} :=
  ⟨OrderLower.bounded, fun h => h.priced.order⟩

theorem gap_dichotomy : OrderLower.{u,v} ∨
    ∃ (I : Type u) (J : Type v) (_fi : Fintype I) (_fj : Fintype J), ∀ L, Gap I J L := by
  by_cases h : OrderLower.{u,v}
  · exact Or.inl h
  right
  rw [order_iff_bounded, BoundedGaps] at h
  push Not at h
  exact h

#print axioms hits_budget
#print axioms cone_amplification
#print axioms order_iff_priced
#print axioms order_iff_bounded
#print axioms gap_dichotomy
end Replication.GraphMargin
