import TetraStereo.Combinatorics.FourLawVLimit

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {u : (ZMod p)ˣ} {s : AddChar (ZMod p) ℂ}
local notation "S" => (Fintype.card (Cyc u) : ℝ)
local notation "R" => ((p:ℝ) - S)
local notation "B" => (univ.erase (0 : ZMod p))

def bundle (u : (ZMod p)ˣ) (M : List (Mode p)) (z : ZMod p) :=
  (M.map fun t => wave u t.1 z).prod

variable (u)
theorem joint (M : List (Mode p)) (v : AddChar (ZMod p) ℂ)
    (e : ∑ z, v z * bundle u M z ≠ 0) :
    ∃ L, List.Forall₂ (Move u) M L ∧ v + modes L = 0 := by
  induction M generalizing v with
  | nil =>
    refine ⟨[],.nil,?_⟩
    simp only [bundle,List.map_nil,List.prod_nil,mul_one] at e
    have ze : v = 0 := by
      by_contra h
      exact e (AddChar.sum_eq_zero_of_ne_one h)
    simp [ze,modes]
  | cons t M ih =>
    have a (z) : v z * bundle u (t::M) z =
        ∑ h : Cyc u, (v + rot h t.1) z * bundle u M z := by
      simp only [bundle,List.map_cons,List.prod_cons,wave,AddChar.add_apply,mul_sum,sum_mul,mul_assoc]
    simp_rw [a] at e
    rw [sum_comm] at e
    obtain ⟨h,_,he⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨L,hL,z⟩ := ih _ he
    refine ⟨(rot h t.1,())::L,.cons (permitted h t) hL,?_⟩
    simpa [modes,add_assoc] using z

theorem at_origin (M : List (Mode p)) : ‖bundle u M 0‖ = S ^ M.length := by
  induction M with
  | nil => simp [bundle]
  | cons t M ih =>
    change ‖wave u t.1 0 * bundle u M 0‖ = _
    rw [norm_mul,origin,Complex.norm_natCast,ih,List.length_cons,pow_succ,mul_comm]

theorem bound_square (M : List (Mode p)) (nz : ∀ t ∈ M, t.1 ≠ 0)
    (z : ZMod p) (hz : z ≠ 0) :
    ‖bundle u M z‖ ^ 2 ≤ R ^ M.length := by
  induction M with
  | nil => simp [bundle]
  | cons t M ih =>
    change ‖wave u t.1 z * bundle u M z‖ ^ 2 ≤ _
    rw [norm_mul,mul_pow,List.length_cons,pow_succ' R M.length]
    have b := bound u (nz t (by simp)) z hz
    exact mul_le_mul b (ih (fun v hv => nz v (List.mem_cons_of_mem _ hv)))
      (sq_nonneg _) ((sq_nonneg _).trans b)

assert_kernel_only joint
assert_kernel_only bound_square

end Closing
end Spectral

end Law

end
end TetraStereo.Four
