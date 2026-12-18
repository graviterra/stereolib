import TetraStereo.Combinatorics.UniversalMolClarSixPlacement

/-! # The discriminating six-spin word and its exact expectation gap -/
namespace TetraStereo.Clar.Patch50.Extension
open Equiv Six Quantum
open scoped Classical
noncomputable section

def M := inclusion.mixture core u v
def N := inclusion.mixture core.swap u v
def focus := extraWord 36

theorem focus_eq :
    focus = observation 12 19 [.inr 0,.inr 5,.inr 8,.inl 0] := rfl

theorem focus_weight : weight focus = 6 := extra_weight 36

theorem focus_sign : spectatorSign (spectators 36) = -1 := by
  change spectatorSign ([.inr 0,.inr 5,.inr 8,.inl 0] : List (Sites Idx)) = -1
  simp [spectatorSign,polarity,rightSide]

theorem signed_change {w : Perm Rest} {j : Fin 39}
    (h : Describes (witnesses j) (inclusion.extend core w)) :
    inclusion.change core w (matrix focus) =
      -(((2:ℂ)⁻¹)^25 * (2^(witnesses j).count * (difference (witnesses j) 36 : ℂ))) := by
  obtain ⟨l,z,c⟩ := h.certify two_holes (pairs_ok j)
  obtain ⟨nd,a,b,_⟩ := spectator_spec 36
  have d := row_difference (invariant_of_drawn l.drawn) (invariant_of_drawn l.swap.drawn)
    z.same cut_sites (by decide) nd a b
  rw [Quad.interference,row_mul,c,focus_sign,neg_one_mul] at d
  have t := congrArg (fun x : ℂ => -x) d.symm
  simp only [neg_neg] at t
  exact t

theorem first_gap : inclusion.change core u (matrix focus) = -((2:ℂ)⁻¹)^17 := by
  rw [signed_change first,show (witnesses 36).count = 8 by decide +kernel,
    show difference (witnesses 36) 36 = 1 by decide +kernel]
  norm_num

theorem second_gap : inclusion.change core v (matrix focus) = 0 := by
  rw [signed_change second,show difference (witnesses 38) 36 = 0 by decide +kernel]
  simp

theorem gap : read M (matrix focus) - read N (matrix focus) = -((2:ℂ)⁻¹)^18 := by
  rw [M,N,Inlay.mixture_change,first_gap,second_gap]
  norm_num

theorem different : ¬ Products M N := by
  intro h
  have d := gap
  rw [focus,products_iff.mp h _ (extra_real 36),sub_self] at d
  norm_num at d

assert_kernel_only focus_weight
assert_kernel_only gap
assert_kernel_only different
end
end TetraStereo.Clar.Patch50.Extension
