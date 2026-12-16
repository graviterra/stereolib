import TetraStereo.Combinatorics.FourLawFCRT

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {n : ℕ} [NeZero n]

def signs (x : ZMod n → Bool) (a : ZMod n) (_ : Unit) : ℂ := spin (x a)

omit [NeZero n] in
theorem signs_rat (x : ZMod n → Bool) : Rational (signs x) := by
  intro a _
  refine ⟨if x a then 1 else -1,?_⟩
  cases h : x a <;> simp [signs,h,spin]

theorem cast_prod (L : List ℝ) : (L.prod : ℂ) = (L.map Complex.ofReal).prod :=
  map_list_prod Complex.ofRealHom L

theorem signs_sum (x : ZMod n → Bool) (L : List (ZMod n × Unit)) :
    ∑ a, shiftedProd (signs x) L a = (trans (L.map Prod.fst) x : ℂ) := by
  simp [shiftedProd,signs,trans,cast_prod,product,step,List.map_map,Function.comp_def]

theorem signs_inj {a b : Bool} (h : (spin a : ℂ) = (spin b : ℂ)) : a = b := by
  cases a <;> cases b <;> norm_num [spin] at *

/-- Six registered positions suffice at every ring length, even when
whole frequency classes vanish. -/
theorem inner_bound (n : ℕ) [NeZero n] : TranslationBound n 6 := by
  intro x y h
  have eq : Deck (3*(1+1)) (signs y) (signs x) := by
    intro L hl
    change ∑ a, shiftedProd (signs y) L a = ∑ a, shiftedProd (signs x) L a
    rw [signs_sum,signs_sum,h _ (by rw [List.length_map];exact hl)]
  obtain ⟨a,ha⟩ := reconstruct additive_cyclic (by decide) (signs_rat y) (signs_rat x) eq
  refine ⟨a,?_⟩
  funext j
  apply signs_inj
  have e := congrFun (congrFun ha j) ()
  simpa only [signs,step,Units.val_one,mul_one] using e

theorem trans_rat (x : ZMod n → Bool) (L : List (ZMod n)) :
    ∃ q : ℚ, (trans L x : ℂ) = (q : ℂ) := by
  choose r hr using signs_rat x
  let M := L.map (fun j => (j,()))
  have me : M.map Prod.fst = L := by simp [M,Function.comp_def]
  refine ⟨∑ a : ZMod n, (M.map fun t => r (a+t.1) t.2).prod,?_⟩
  have e := signs_sum x M
  rw [me] at e
  rw [← e]
  simp [shiftedProd,hr,List.map_map,Function.comp_def]

assert_kernel_only inner_bound

end Spectral

end Law

end
end TetraStereo.Four
