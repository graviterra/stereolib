import TetraStereo.Combinatorics.FourLawQComposeRing

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

variable {D : R n} {h : ℕ} {r : ℤ}

theorem overlap (D : R n) (u : Dir n) (g : ZMod n) (r : ℤ) :
    excess D r u g = (∑ i, move u D i * D (i-g)) - r := by
  change (move u D * move (-1) D) g - (r • allSites n) g = _
  simp only [conv,move_neg,scale_at,all_at,mul_one,neg_add_rev,neg_neg,sub_eq_neg_add]

theorem Regular.norm (reg : Regular D h r) : ∑ i, D i * D i = h + r := by
  have e := congrArg (fun A : R n => A 0) reg
  change (D * move (-1) D) 0 = ((h:ℤ) • (1:R n)) 0 + (r • allSites n) 0 at e
  simp only [conv,move_neg,add_zero,neg_neg,scale_at,all_at,mul_one] at e
  rwa [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply,if_pos rfl,mul_one] at e

theorem Regular.peak (reg : Regular D h r) (pow : 0 < h → Powers n h) (a : Dir n) :
    ∃ g, (h:ℤ) ≤ excess D r (a^2) g := by
  have tot : ∑ i, excess D r (a^2) i = (h:ℤ) := by
    have e := congrArg (fun A : R n => A 0) (reg.total (a^2))
    change (excess D r (a^2) * allSites n) 0 = ((h:ℤ) • allSites n) 0 at e
    simpa only [conv,scale_at,all_at,mul_one] using e
  by_contra! low
  by_cases z : 0 < h
  · have link (u : Dir n) : excess D r (u^2) * move (u^2) (excess D r (u^2)) =
        (h:ℤ) • excess D r ((u^2)^2) := by
      rw [sq (u^2)]
      exact reg.compose (u^2) (u^2)
    have div := divide_all h z (pow z) (fun u => excess D r (u^2)) link
    have le : ∑ i, excess D r (a^2) i ≤ 0 := by
      refine sum_nonpos (fun i _ => le_of_not_gt ?_)
      intro gt
      exact not_le.mpr (low i) (Int.le_of_dvd gt (div a i))
    omega
  have le := sum_neg (fun i (_ : i ∈ (univ : Finset (ZMod n))) =>
    show excess D r (a^2) i < 0 by have := low i;omega) univ_nonempty
  omega

/-- An integral constant-off-zero autocorrelation vector is carried to a
translate by each square multiplier under the stated residue condition. -/
theorem Regular.matching (reg : Regular D h r) (pow : 0 < h → Powers n h) (a : Dir n) :
    ∃ g, ∀ i, move (a^2) D i = D (i-g) := by
  obtain ⟨g,hg⟩ := reg.peak pow a
  rw [overlap] at hg
  let F := fun i => move (a^2) D i
  let B := fun i => D (i-g)
  have f : ∑ i, F i * F i = h + r := by
    simp only [F,move_at]
    exact (Equiv.sum_comp ((a^2)⁻¹).mulRight (fun i => D i * D i)).trans reg.norm
  have b : ∑ i, B i * B i = h + r :=
    (Equiv.sum_comp (Equiv.subRight g) (fun i => D i * D i)).trans reg.norm
  have z : ∑ i, (F i - B i)^2 = 0 := by
    apply le_antisymm _ (sum_nonneg (fun i _ => sq_nonneg _))
    simp_rw [show ∀ i, (F i - B i)^2 = F i * F i + B i * B i - 2 * (F i * B i) from
      fun i => by ring,sum_sub_distrib,sum_add_distrib,← mul_sum,f,b]
    change (h:ℤ) ≤ (∑ i, F i * B i) - r at hg
    linarith
  refine ⟨g,fun i => sub_eq_zero.mp ?_⟩
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (F i-B i))).mp z i (mem_univ _))

assert_kernel_only Regular.matching

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
