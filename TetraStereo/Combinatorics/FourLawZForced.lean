import TetraStereo.Combinatorics.FourLawZAlternating

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}

variable {s : AddChar (Steps p) ℂ} {a : ℕ} {u : Dir p}

theorem profile_formula (x : ZMod p → Bool) (d : Steps p) (i : ZMod p) :
    profile x d i = ((4 * Multiplier.hits x (i*d.toMul.val) -
        4 * (∑ j, Multiplier.bits x j) + p : ℤ) : ℂ) := by
  rw [profile,← signed_read,rescale,Multiplier.correlation]
  push_cast
  rfl

theorem from_alternating (hp : Odd p) (h : Fixed x (-1))
    (k : ℕ) (hu : u.val = (2:ZMod p)^k)
    (w : ∀ t : AddChar (Steps p) ℂ, ∀ i, coeff (profile x) t i ≠ 0 →
      t (Additive.ofMul u) = 1 ∨ t (Additive.ofMul u) ^ 2 = -1) : Fixed x u := by
  refine no_alternation hp h u k hu (fun i => ?_)
  have e := alternate (d := Additive.ofMul u) (profile x) i (fun t => w t i)
  have f (r : ℕ) : (-(r • Additive.ofMul u)).toMul.val = (u⁻¹).val^r := by
    change (↑((u^r)⁻¹) : ZMod p) = _
    rw [← inv_pow]; rfl
  have a : ((0 : Steps p).toMul.val) = 1 := rfl
  have b : (-(Additive.ofMul u)).toMul.val = (u⁻¹).val := rfl
  simp only [profile_formula,a,b,f,mul_one,← Int.cast_add] at e
  have z := Int.cast_injective (α := ℂ) e
  omega

theorem fixed_profile (h : Fixed x u) (t : Steps p) :
    profile x (Additive.ofMul u+t) = profile x t := by
  have z : step 0 (Additive.ofMul u+t).toMul x = step 0 t.toMul x := by
    funext i
    change x (0+i*(u*t.toMul).val) = x (0+i*t.toMul.val)
    rw [Units.val_mul,mul_comm u.val,← mul_assoc,zero_add,zero_add,h]
  funext i
  unfold profile Select.read feature
  rw [z]

theorem fixed_mode {i : ZMod p} (h : Fixed x u) (nz : coeff (profile x) s i ≠ 0) :
    s (Additive.ofMul u) = 1 := by
  have a := coeff_translate (profile x) s i (Additive.ofMul u)
  simp only [fixed_profile h] at a
  have b : s (-(Additive.ofMul u)) = 1 := mul_right_cancel₀ nz (a.symm.trans (one_mul _).symm)
  have e := s.map_add_eq_mul (-(Additive.ofMul u)) (Additive.ofMul u)
  rw [neg_add_cancel,s.map_zero_eq_one,b,one_mul] at e
  exact e.symm

/-- The binary norm obstruction forces the doubled character to be live. -/
theorem forced (hp : Odd p) (h : Fixed x (-1)) (hg : Generated g)
    {i : ZMod p} (ns : coeff (profile x) s i ≠ 0) (dy : orderOf (s g) = 2^a)
    (cover : ∀ n, Orders (profile x) g n → n ∣ orderOf (s g))
    (k : ℕ) (hu : u.val = (2:ZMod p)^k) (hd : s (Additive.ofMul u)^2 = -1) :
    ∃ l, coeff (profile x) (2 • s) l ≠ 0 := by
  by_contra! bad
  have f := from_alternating hp h k hu (fun _ _ nz =>
    alternative hg (profile_rat x) dy cover hd bad nz)
  rw [fixed_mode f ns] at hd
  norm_num at hd

assert_kernel_only forced
#print axioms forced

end
end TetraStereo.Four.Law.Spectral.Binary
