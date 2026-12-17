import TetraStereo.Combinatorics.FourLawQMix

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

variable {G : Type} [AddCommGroup G] [Fintype G]

def back (v : Values G) : Values G := fun i => v (-i)

def amp (v : Values G) (s : AddChar G ℂ) := coeff v s ()
def bis (v : Values G) (s : AddChar G ℂ) := amp v s ^ 2 * amp v (-(2 • s))
def Together (v w : Values G) := PairEqual v (back v) w (back w) 3

variable {v w : Values G}

theorem reflected (v : Values G) (s : AddChar G ℂ) : amp (back v) s = amp v (-s) := by
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun i => ?_
  change s i * v (-i) () = (-s) (-i) * v (-i) ()
  simp

theorem Together.mean (e : Together v w) : amp v 0 = amp w 0 := by
  have h := relation e [(0,())] (by simp) (by simp [modes])
  simp only [spectrum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  change amp v 0 + amp (back v) 0 = amp w 0 + amp (back w) 0 at h
  rw [reflected,reflected,neg_zero] at h
  linear_combination h / 2

theorem Together.power (e : Together v w) (s : AddChar G ℂ) :
    amp v s * amp v (-s) = amp w s * amp w (-s) := by
  have h := relation e [(s,()),(-s,())] (by simp) (by simp [modes])
  simp only [spectrum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  change amp v s * amp v (-s) + amp (back v) s * amp (back v) (-s) =
    amp w s * amp w (-s) + amp (back w) s * amp (back w) (-s) at h
  simp only [reflected,neg_neg] at h
  linear_combination h / 2

theorem twin (a b c d : ℂ) (h : a+b=c+d) (e : a*b=c*d) : a=c ∨ a=d := by
  have g : (a-c)*(a-d) = 0 := by linear_combination a*h - e
  simpa [mul_eq_zero,sub_eq_zero] using g

theorem Together.orient (e : Together v w) (s : AddChar G ℂ) :
    bis v s = bis w s ∨ bis v s = bis (back w) s := by
  apply twin _ (bis (back v) s)
  · have h := relation e [(s,()),(s,()),(-(2 • s),())] (by simp)
      (by simp [modes,two_smul,← add_assoc])
    simpa [bis,amp,spectrum,sq,mul_assoc] using h
  have z (u : Values G) : bis u s * bis (back u) s =
      (amp u s * amp u (-s)) ^ 2 * (amp u (2 • s) * amp u (-(2 • s))) := by
    simp only [bis,reflected,neg_neg]
    ring
  rw [z,z,e.power,e.power]

assert_kernel_only Together.orient

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
