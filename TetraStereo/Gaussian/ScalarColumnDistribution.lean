import TetraStereo.Gaussian.ScalarColumnLaw
import TetraStereo.Gaussian.ScalarColumnConvex
import TetraStereo.Gaussian.ScalarColumnCopies

/-!
# Graviterra — the degree distribution of an old-preserving operator

This distribution and its characterization require no decomposition
into simple pieces. It is defined by ranks in the marked geometry.
It lies wholly at infinity exactly for the avoiding operators.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

namespace DegreeLaw

theorem all_infinite (p : DegreeLaw) : p.infinity = 1 ↔ ∀ n, p.mass n = 0 := by
  constructor
  · intro e n
    have le := p.total.summable.sum_le_tsum {n} (fun i _ => p.finite_nonneg i)
    rw [Finset.sum_singleton,p.total.tsum_eq,e,sub_self] at le
    exact le_antisymm le (p.finite_nonneg n)
  intro h
  have e := p.total
  rw [funext h] at e
  exact (sub_eq_zero.mp (e.unique hasSum_zero)).symm

theorem infinity_iff (p : DegreeLaw) : p.infinity = 1 ↔ ∀ n, p.transform n = 0 := by
  rw [all_infinite]
  constructor
  · intro h n; simp [transform,h]
  intro h n
  cases n with
  | zero => rw [mass_zero,h]
  | succ k => simp only [mass_succ,h,sub_self]

theorem no_mass (p : DegreeLaw) (n : ℕ) :
    p.transform n = 0 ↔ ∀ k < n, p.mass k = 0 := by
  unfold transform
  rw [Finset.sum_eq_zero_iff_of_nonneg (by
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hi).le))
      (p.finite_nonneg i))]
  constructor
  · intro h k hk
    exact (mul_eq_zero.mp (h k (Finset.mem_range.mpr hk))).resolve_left
      (sub_pos.mpr (Nat.cast_lt.mpr hk)).ne'
  exact fun h k hk => by rw [h k (Finset.mem_range.mp hk),mul_zero]

end DegreeLaw

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : Space S →+ Space S} {n : ℕ}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def distribution : DegreeLaw := DegreeLaw.ofSlopes (slope D X)
  (slope_nonneg hd cl l hx keep) (convex hd cl l hx keep) (slope_bound hd cl l hx)

include hd cl l hx keep

theorem representation : (distribution hd cl l hx keep).transform = potential D X :=
  DegreeLaw.recover _ _ _ _ _ (potential_zero hd cl l hx) (fun _ => rfl)

theorem unique_law : ∃! p : DegreeLaw, p.transform = potential D X :=
  ⟨_,representation hd cl l hx keep,fun _ e =>
    DegreeLaw.injective (e.trans (representation hd cl l hx keep).symm)⟩

theorem distribution_width (J : Type) [Fintype J] (n : ℕ) :
    IsGreatest {a : ℝ | ∃ P : Set (Index n J → Space S), D.has P ∧ gain X P = a}
      ((Fintype.card J : ℝ) * (distribution hd cl l hx keep).transform n) := by
  rw [representation]
  exact sharp_width hd cl l hx J n

theorem length_iff :
    Density D X n ↔ ∀ k < n, (distribution hd cl l hx keep).mass k = 0 := by
  rw [← DegreeLaw.no_mass,representation,passing hd hx cl l]

theorem avoidance_iff :
    Avoids D X ↔ (distribution hd cl l hx keep).infinity = 1 := by
  rw [← all_iff hd cl l hx keep,DegreeLaw.infinity_iff,representation]
  exact forall_congr' fun _ => passing hd hx cl l

#print axioms DegreeLaw.infinity_iff
#print axioms DegreeLaw.no_mass
#print axioms representation
#print axioms unique_law
#print axioms distribution_width
#print axioms length_iff
#print axioms avoidance_iff

end Graviterra.ScalarIteration
end
