import TetraStereo.Combinatorics.UniversalChoiceDualLocal
import TetraStereo.Combinatorics.UniversalChoiceDualCoordinatesBound
import TetraStereo.Combinatorics.UniversalChoiceDualSearch

/-! # Exact criterion for linear prediction from squared distances

Assume the nominal readings and signed target occur together. Even a
bound in an arbitrarily small measurement neighbourhood, when tested
in dimension n−1 on n labels, forces a scalar certificate with the
same constant. The certificate controls every real inner-product space.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M : Type} [Fintype I] [Fintype M] (edges : M → I × I) (target : I × I)
  (s : ℝ) (a : M → ℝ) (b K ρ : ℝ)

abbrev TestSpace (I : Type) [Fintype I] := EuclideanSpace ℝ (Fin (Fintype.card I - 1))

def Stable : Prop := ∀ x : I → TestSpace I,
  ‖(spatial edges target s x).1 - a‖ < ρ →
  s * ‖x target.1 - x target.2‖^2 ≤ b + K * ‖(spatial edges target s x).1 - a‖

theorem criterion (ref : (a,b) ∈ traces (scalar edges target s)) (hk : 0 ≤ K) (pos : 0 < ρ) :
    Stable edges target s a b K ρ ↔ ∃ w, Controls edges target s a b K w := by
  rw [← local_iff edges target s ref hk pos]
  constructor
  · intro h p hp
    obtain ⟨x,rfl⟩ := (traces_iff_fixed edges target s p).mp hp
    exact h x
  exact fun h x => h _ (spatial_mem edges target s x)

variable {edges target s a b K ρ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Controls.predict {w : M → ℝ} (cert : Controls edges target s a b K w) (x : I → V) :
    s * ‖x target.1 - x target.2‖^2 ≤ (∑ m, w m * ‖x (edges m).1 - x (edges m).2‖^2) ∧
    s * ‖x target.1 - x target.2‖^2 ≤ b + K * ‖(ambient edges target s x).1 - a‖ := by
  have hk : 0 ≤ K := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans cert.2.1
  have c : certifies (scalar edges target s) a b K (applyWeights w) :=
    ⟨cert.1,(weights_budget w hk).mpr cert.2.1,cert.2.2⟩
  have u := (tight_iff.mpr c).2.2 _ (ambient_mem edges target s x)
  have t := (weights_budget w hk).mpr cert.2.1 ((ambient edges target s x).1 - a)
  rw [map_sub,show applyWeights w a = b from cert.1] at t
  exact ⟨u,u.trans (by linarith only [(abs_le.mp t).2])⟩

theorem Stable.global (ref : (a,b) ∈ traces (scalar edges target s)) (hk : 0 ≤ K) (pos : 0 < ρ)
    (h : Stable edges target s a b K ρ) (x : I → V) :
    s * ‖x target.1 - x target.2‖^2 ≤ b + K * ‖(ambient edges target s x).1 - a‖ := by
  obtain ⟨_,cert⟩ := (criterion _ _ _ _ _ _ _ ref hk pos).mp h
  exact (cert.predict x).2

section Search
variable [DecidableEq I] [DecidableEq M] {atoms : List I} {ms : List M}
    (hi : ∀ i, i ∈ atoms) (hm : ∀ m, m ∈ ms)
    {q : ℚ} {A : M → ℚ} {B L : ℚ}
    (ref : ((fun m => (A m:ℝ)),(B:ℝ)) ∈ traces (scalar edges target q))
    (hk : 0 ≤ L) (pos : 0 < ρ)
include hi hm ref hk pos

theorem search_iff_stable :
    (∃ r, search atoms ms edges target q A B L = some r) ↔
      Stable edges target q (fun m => (A m:ℝ)) B L ρ := by
  rw [search_exists hi hm,criterion _ _ _ _ _ _ _ ref (by exact_mod_cast hk) pos]

theorem failure_witness (h : search atoms ms edges target q A B L = none) :
    ∃ x : I → TestSpace I,
      ‖(spatial edges target q x).1 - (fun m => (A m:ℝ))‖ < ρ ∧
      (B:ℝ) + (L:ℝ) * ‖(spatial edges target q x).1 - (fun m => (A m:ℝ))‖ <
        (q:ℝ) * ‖x target.1 - x target.2‖^2 := by
  have bad := mt (search_iff_stable hi hm ref hk pos).mpr (by simp [h])
  unfold Stable at bad
  push Not at bad
  exact bad
end Search

assert_kernel_only criterion
assert_kernel_only Controls.predict
assert_kernel_only Stable.global
assert_kernel_only search_iff_stable
assert_kernel_only failure_witness
end TetraStereo.Combinatorics.Universal.Choice.Dual
