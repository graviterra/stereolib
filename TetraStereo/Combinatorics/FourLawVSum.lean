import TetraStereo.Combinatorics.FourLawVSymmetry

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
open scoped ComplexConjugate

abbrev Cyc (u : (ZMod p)ˣ) := Subgroup.zpowers u

def rot (h : Cyc u) (s : AddChar (ZMod p) ℂ) :=
  h.val.val.val • s

theorem action (h : Cyc u) (s : AddChar (ZMod p) ℂ) (z : ZMod p) :
    rot h s z = s (z * h.val.val) := by
  rw [rot,AddChar.nsmul_apply,← s.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

theorem permitted (h : Cyc u) (t : Mode p) : Move u t (rot h t.1,()) := by
  obtain ⟨j,hj⟩ := show h.val ∈ Submonoid.powers u from mem_powers_iff_mem_zpowers.mpr h.property
  exact ⟨j,fun i => (action h t.1 i).trans (by rw [← hj];rfl)⟩

theorem inject (u : (ZMod p)ˣ) (hs : s ≠ 0) :
    Function.Injective (fun h : Cyc u => rot h s) := by
  intro h g he
  let e : ZMod p ≃+ AddChar (ZMod p) ℂ := AddChar.zmodAddEquiv
  have nz : e.symm s ≠ 0 := by simpa
  have eq := congrArg e.symm he
  simp only [rot,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at eq
  exact Subtype.ext (Units.ext (mul_right_cancel₀ nz eq))

def wave (u : (ZMod p)ˣ) (s : AddChar (ZMod p) ℂ) (z : ZMod p) : ℂ :=
  ∑ h : Cyc u, rot h s z

theorem orthogonal (a b : AddChar (ZMod p) ℂ) :
    ∑ z, a z * conj (b z) = if a = b then (p : ℂ) else 0 := by
  have e (z) : a z * conj (b z) = (a + -b) z := by
    rw [← AddChar.inv_apply_eq_conj,← AddChar.neg_apply']
    rfl
  simp only [e]
  split
  · next h => simp [h,ZMod.card]
  · next h => exact AddChar.sum_eq_zero_of_ne_one (show a + -b ≠ 0 by rw [← sub_eq_add_neg];exact sub_ne_zero.mpr h)

theorem energy (u : (ZMod p)ˣ) (hs : s ≠ 0) :
    ∑ z, ‖wave u s z‖ ^ 2 = (Fintype.card (Cyc u) : ℝ) * p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',wave,map_sum,sum_mul,mul_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  have e (h : Cyc u) : ∑ z, ∑ g : Cyc u, rot g s z * conj (rot h s z) = (p:ℂ) := by
    rw [sum_comm]
    simp [orthogonal,(inject u hs).eq_iff]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

assert_kernel_only energy

end Closing
end Spectral

end Law

end
end TetraStereo.Four
