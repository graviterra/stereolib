import TetraStereo.Combinatorics.FourLawPBlock

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

namespace Witness
variable {H : Type} [AddCommGroup H] [Fintype H]

def signTwo (i : ZMod 2) : ℤ := ![1,-1] i

/-- Two independent odd coordinates, each multiplied by the same sign.
A relative reversal cannot be seen until three readings of each occur. -/
theorem two_odd [NeZero q] (hn : 3 ≤ n) (hq : 3 ≤ q) :
    Obstruction ((ZMod 2 × ZMod q) × ZMod n) 5 := by
  let B : ZMod 2 × ZMod q → ℤ := fun a => signTwo a.1
  let F : ZMod 2 × ZMod q → ℤ := fun a => B a * spike a.2
  have mul : ∀ i j, signTwo (i+j) = signTwo i * signTwo j := by decide +kernel
  have sq : ∀ i, signTwo i ^ 2 = 1 := by decide +kernel
  have flip : ∀ i, signTwo (1+i) = -signTwo i := by decide +kernel
  have zero : ∑ i, signTwo i = 0 := by decide +kernel
  refine conflict F B hn (fun u v => mul _ _) (fun u => sq _) rfl ?_ ?_
  · rintro ⟨i,j⟩ h
    have e : signTwo i * spike j = spike (0 : ZMod q) := by
      simpa [F,B,show signTwo 0 = 1 by rfl] using h
    change signTwo i = 1
    rcases (show ∀ i, signTwo i = 1 ∨ signTwo i = -1 by decide +kernel) i with g|g
    · exact g
    rw [g,neg_one_mul,neg_eq_iff_eq_neg] at e
    exact False.elim (spike_asym hq _ e)
  rintro (_|⟨a,_|⟨b,_|⟨c,L⟩⟩⟩) h
  · rw [Fintype.sum_prod_type_right]
    simp [block,B,zero]
  · rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro u _
    have form (v) : block F [a] (u,v) * B (u,v) = signTwo a.1 * spike (v+a.2) := by
      simp only [head_mul,F,B,Prod.fst_add,Prod.snd_add,mul]
      change signTwo u * signTwo a.1 * spike (v+a.2) * 1 * signTwo u = _
      linear_combination signTwo a.1 * spike (v+a.2) * sq u
    simp_rw [form]
    have z : ∑ v, spike (v+a.2) = 0 := (Equiv.sum_comp (Equiv.addRight a.2) spike).trans spike_zero
    rw [← mul_sum,z,mul_zero]
  · rw [Fintype.sum_prod_type_right]
    apply sum_eq_zero
    intro v _
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide +kernel,
      sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [head_mul,F,B,Prod.fst_add,Prod.snd_add,zero_add,flip,
      show signTwo 0 = 1 by rfl,show signTwo 1 = -1 by rfl]
    change _ * (_ * 1) * 1 + _ * (_ * 1) * (-1) = (0:ℤ)
    ring
  simp at h

assert_kernel_only two_odd

end Witness

end Spectral

end Law

end
end TetraStereo.Four
