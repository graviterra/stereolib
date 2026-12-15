import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonDense
import Mathlib.Order.Interval.Set.Infinite

/-!
# A rank jump at zero tolerance for rational right probes

At unit length the negative branch has one exact real continuation per
left input. Restricting the right parameter to rationals leaves only
zero and singleton rows, with infinitely many singletons attained.
Any positive outward tolerance below the bound in `Window` restores
continuum rank, even though the probes are still countable.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal

def unitTest (i : Input) (q : ℚ) := relation 1 1 true i (atValue q)

theorem unitTest_unique {i : Input} {p : ℚ} (hp : unitTest i p) (q : ℚ) :
    unitTest i q ↔ p = q := by
  constructor
  · intro hq
    have one := unique_negative ((left_iff (atValue i.val)).mpr i.property)
    have eq : atValue p = atValue q := one.unique hp hq
    exact Rat.cast_injective (α := ℝ) (congrFun eq ())
  rintro rfl
  exact hp

theorem hit_interval (q : ℚ) (hq : q ∈ Ioo (-1/2:ℚ) (-1/4)) : ∃ i, unitTest i q := by
  have l : -1/2 < (q:ℝ) := by exact_mod_cast hq.1
  have u : (q:ℝ) < -1/4 := by exact_mod_cast hq.2
  have a : residual 1 0 q < 0 := by
    unfold residual
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr u),l]
  have b : 0 < residual 1 (1/2) q := by
    unfold residual
    linarith only [sq_nonneg (q:ℝ),u]
  have c : Continuous (fun x => residual 1 x q) := by unfold residual; fun_prop
  obtain ⟨v,hv,r⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) c.continuousOn
    (show (0:ℝ) ∈ Icc (residual 1 0 q) (residual 1 (1/2) q) from ⟨a.le,b.le⟩)
  refine ⟨⟨v,hv⟩,(ring_iff ..).mpr ⟨?_,(exact_ring ..).mp r⟩⟩
  intro _
  change (q:ℝ) ∈ Ioo (-1:ℝ) 0
  exact ⟨by linarith,by linarith⟩

theorem unit_rational_rank (K : Type) [Field K] :
    Module.rank K (Submodule.span K (range fun i => incidence unitTest K i)) = ℵ₀ := by
  classical
  apply le_antisymm
  · let basis := fun p : ℚ => incidence (fun p q : ℚ => p = q) K p
    refine le_trans ?_ ((rank_span_le (R := K) (range basis)).trans (Cardinal.mk_range_le.trans mk_le_aleph0))
    apply Submodule.rank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases ex : ∃ p, unitTest i p
    · obtain ⟨p,hp⟩ := ex
      apply Submodule.subset_span
      refine ⟨p,?_⟩
      funext q
      simp [basis,incidence,unitTest_unique hp q]
    have zero : incidence unitTest K i = 0 := by
      funext q
      simp [incidence,show ¬unitTest i q from fun g => ex ⟨q,g⟩]
    change incidence unitTest K i ∈ Submodule.span K (range basis)
    rw [zero]
    exact Submodule.zero_mem _
  let J := Ioo (-1/2:ℚ) (-1/4)
  haveI : Infinite ↥J := (Ioo_infinite (by norm_num : (-1/2:ℚ) < -1/4)).to_subtype
  let S : J → ℚ → Prop := fun j q => j.val = q
  have li := triangular_independent S K (by
    intro i
    exact ⟨i.val,rfl,fun j lt e => lt.ne' (Subtype.ext e)⟩)
  have big : ℵ₀ ≤ Module.rank K (Submodule.span K (range fun i => incidence S K i)) := by
    rw [rank_span li]
    have eq : #(range fun i => incidence S K i) = #J := by
      simpa using Cardinal.mk_range_eq_of_injective li.injective
    rw [eq]
    exact aleph0_le_mk _
  apply big.trans
  apply Submodule.rank_mono
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hp⟩ := hit_interval j.val j.property
  refine ⟨i,?_⟩
  funext q
  simp [S,incidence,unitTest_unique hp q]

assert_kernel_only unitTest_unique
assert_kernel_only hit_interval
assert_kernel_only unit_rational_rank
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
