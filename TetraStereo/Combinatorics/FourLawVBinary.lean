import TetraStereo.Combinatorics.FourLawVContrast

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
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

theorem sixth (x : ZMod p → Bool) : scale x ^ 6 =
    ((Fintype.card (ZMod p) : ℂ) * 2)^6 := by
  unfold scale
  cases x 0 <;> norm_num [spin]
  ring

theorem factor (x : ZMod p → Bool) (L : List (Steps p × Unit)) (d : Steps p) :
    ((L.map Prod.fst).map (diff x d)).prod = scale x ^ L.length * shiftedProd (mark x) L d := by
  induction L with
  | nil => simp [shiftedProd]
  | cons t L ih =>
    simp only [List.map_cons,List.prod_cons,ih,normalize,List.length_cons,pow_succ]
    simp only [shiftedProd,List.map_cons,List.prod_cons]
    change scale x * mark x (d+t.1) () * _ =
      _ * (mark x (d+t.1) () * _)
    ring

theorem padded (x : ZMod p → Bool) (L : List (Steps p × Unit)) (e : L.length = 6) :
    join x [] (L.map Prod.fst) =
      ((Fintype.card (ZMod p) : ℂ) * 2)^6 * ∑ d, shiftedProd (mark x) L d := by
  simp only [join,factor,e,sixth,spectrum,List.map_nil,List.prod_nil,one_mul,mul_sum]

omit [Fact p.Prime] in
theorem reduce (x : ZMod p → Bool) (a : Steps p × Unit)
    (L : List (Steps p × Unit)) (r : ℕ) (d : Steps p) :
    shiftedProd (mark x) (a :: (List.replicate r a ++ L)) d =
      shiftedProd (mark x) (a::L) d := by
  simp only [shiftedProd,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
    List.map_replicate,List.prod_replicate]
  unfold mark
  split <;> simp

theorem binary (t : Tie6 x y) (hx : Fixed x u) (hy : Fixed y u) (cl : Closes u) :
    Deck 6 (mark x) (mark y) := by
  have equal (L : List (Steps p × Unit)) (h : L.length = 6) :
      ∑ d, shiftedProd (mark x) L d = ∑ d, shiftedProd (mark y) L d := by
    have e := joined t hx hy cl [] (L.map Prod.fst) (by simp [h]) (by simp)
    rw [padded x L h,padded y L h] at e
    exact mul_left_cancel₀ (by exact pow_ne_zero _ (mul_ne_zero
      (by exact_mod_cast Fintype.card_ne_zero) (by norm_num)) :
      ((Fintype.card (ZMod p) : ℂ) * 2)^6 ≠ 0) e
  intro L h
  cases L with
  | nil => simp
  | cons a L =>
    have e := equal (a :: (List.replicate (5-L.length) a ++ L)) (by
      simp only [List.length_cons,List.length_append,List.length_replicate] at *; omega)
    simp only [reduce] at e
    exact e

assert_kernel_only binary

end Closing
end Spectral

end Law

end
end TetraStereo.Four
