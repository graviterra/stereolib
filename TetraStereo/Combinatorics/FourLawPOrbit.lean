import TetraStereo.Combinatorics.FourLawPTriple

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

abbrev Steps (n : ℕ) := Additive (ZMod n)ˣ
variable {a b k : ℕ} {x y : ZMod n → Bool}

/-- The step-indexed correlation channels with colors registered. -/
def light (a : ℕ) (x : ZMod n → Bool) (d : Steps n) (i : Channel n a) : ℂ :=
  feature x d.toMul false i.val

theorem light_rat (a : ℕ) (x : ZMod n → Bool) : Rational (light a x) := by
  intro d i
  exact trans_rat _ _

def ask (d : Steps n) (t : Steps n × Channel n a) : Query n :=
  (t.1.toMul*d.toMul,false,t.2.val)

def flash (L : List (Steps n × Channel n a)) (x : ZMod n → Bool) : ℝ :=
  ∑ d, panel (L.map (ask d)) x

theorem flash_order (L : List (Steps n × Channel n a)) :
    Order raw (a*L.length) (flash L) := by
  apply Order.sum' (f := fun d => panel (L.map (ask d)))
  intro d
  have e : (L.map (ask d)).length = L.length := List.length_map _
  apply (panel_order (a := a) (L.map (ask d)) ?_).raise (by rw [e])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact j.2.property

theorem flash_affine (L : List (Steps n × Channel n a)) (i : ZMod n) (u : (ZMod n)ˣ)
    (x : ZMod n → Bool) : flash L (step i u x) = flash L x := by
  unfold flash
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Additive.ofMul u))]
  refine sum_congr rfl fun d _ => ?_
  unfold panel
  rw [List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  have e := shifted (ask d t) x i u false
  simpa [ask,inspect,orient,mul_assoc] using e

theorem flash_sum (L : List (Steps n × Channel n a)) (x : ZMod n → Bool) :
    ∑ d, shiftedProd (light a x) L d = (flash L x : ℂ) := by
  rw [flash,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold shiftedProd panel
  rw [cast_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  change (feature x (d.toMul*t.1.toMul).val false t.2.val : ℂ) =
    (feature x (t.1.toMul*d.toMul).val false t.2.val : ℂ)
  rw [mul_comm]

theorem light_deck (ev : Even k) (sz : a*b ≤ k)
    (same : wt x = wt y) (ub : wt x ≠ wt (flip x)) (eq : scans k x = scans k y) :
    Deck b (light a x) (light a y) := by
  intro L hl
  change ∑ d, shiftedProd (light a x) L d = ∑ d, shiftedProd (light a y) L d
  rw [flash_sum,flash_sum,Spacing.oriented ev same ub eq
    ((flash_order L).raise ((Nat.mul_le_mul_left a hl).trans sz)) (flash_affine L)]

assert_kernel_only light_deck

end Spectral

end Law

end
end TetraStereo.Four
