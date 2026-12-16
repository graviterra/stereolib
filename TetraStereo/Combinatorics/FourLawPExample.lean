import TetraStereo.Combinatorics.FourLawPInteger

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

theorem rescale (x : ZMod n → Bool) (j : ZMod n) (d : (ZMod n)ˣ) :
    signedPair x j d = signedPair x (j*d.val) 1 := by
  refine Fintype.sum_equiv d.mulRight _ _ (fun i => ?_)
  simp [add_mul,show d.mulRight i = i*d.val from rfl]

namespace Example31

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

def word (i : ZMod 31) : Bool :=
  ![true,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false,
    true,false,false,true,true,false,false,false,true,true,false,true,false,false,false] i

def table (j : ZMod 31) : ℤ :=
  ![31,-1,-1,-1,3,-5,-1,-1,-1,-1,-1,-5,-1,-1,3,-1,
    -1,3,-1,-1,-5,-1,-1,-1,-1,-1,-5,3,-1,-1,-1] j

def weights (j : ZMod 31) : ℤ :=
  ![0,-43,47,92,137,-118,-43,-88,2,152,-28,-163,47,17,2,-133,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] j

theorem autocorrelation : ∀ j, signedPair word j 1 = table j := by decide +kernel

theorem inversion : ∀ d : ZMod 31, d ≠ 0 → (0 : ℤ) + ∑ j, weights j * table (j*d) =
    (if d = 1 then 1800 else 0) + (if d = -1 then 1800 else 0) := by decide +kernel

theorem selects : Selectable word := by
  haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply certificate 0 weights 1800 (by decide) 1 (-1) (by decide +kernel)
  · intro d hd
    let u : (ZMod 31)ˣ := Units.mk0 d hd
    have e (j) : signedPair word j d = table (j*d) :=
      (rescale word j u).trans (autocorrelation _)
    simp_rw [e]
    exact inversion d hd
  exact fun u => u.ne_zero

theorem identify (y : ZMod 31 → Bool) :
    parityCounts 8 word = parityCounts 8 y ↔ word ∈ views y := by
  haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact prime_eight (by decide) word y selects

assert_kernel_only identify

end Example31

end Select

end Spectral

end Law

end
end TetraStereo.Four
