import TetraStereo.Combinatorics.FourLawSZFourfold

/-! Mixed blocks of different arities on the original parity measurements. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} [NeZero n] {a b r l k : ℕ}
variable {x y : ZMod n → Bool}

def piece (L : List (Steps n × Channel n a)) (d : Steps n) := panel (L.map (ask d))

theorem piece_order (L : List (Steps n × Channel n a)) (d : Steps n) :
    Order raw (a*L.length) (piece L d) := by
  unfold piece
  apply (panel_order (a := a) (L.map (ask d)) ?_).raise (by rw [List.length_map])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact j.2.property

theorem piece_move (L : List (Steps n × Channel n a)) (d : Steps n)
    (i : ZMod n) (u : (ZMod n)ˣ) (x : ZMod n → Bool) :
    piece L d (step i u x) = piece L (d + Additive.ofMul u) x := by
  unfold piece panel
  rw [List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  have e := shifted (ask d t) x i u false
  simpa [ask,inspect,orient,mul_assoc] using e

theorem piece_cast (L : List (Steps n × Channel n a)) (x : ZMod n → Bool) (d : Steps n) :
    shiftedProd (light a x) L d = (piece L d x : ℂ) := by
  unfold piece shiftedProd panel
  rw [cast_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  change (feature x (d.toMul*t.1.toMul).val false t.2.val : ℂ) =
    (feature x (t.1.toMul*d.toMul).val false t.2.val : ℂ)
  rw [mul_comm]

theorem mixed_sum (ev : Even k) (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (eq : scans k x = scans k y) (L : List (Steps n × Channel n a))
    (M : List (Steps n × Channel n b)) (cost : a*L.length + b*M.length ≤ k) :
    ∑ d, shiftedProd (light a x) L d * shiftedProd (light b x) M d =
    ∑ d, shiftedProd (light a y) L d * shiftedProd (light b y) M d := by
  let f (w : ZMod n → Bool) := ∑ d, piece L d w * piece M d w
  have ord : Order raw k f :=
    (Order.sum' (f := fun d w => piece L d w * piece M d w) _
      (fun d => (piece_order L d).mul (piece_order M d))).raise cost
  have inv (i : ZMod n) (u : (ZMod n)ˣ) (w : ZMod n → Bool) : f (step i u w) = f w := by
    unfold f
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Additive.ofMul u))]
    simp only [piece_move, Equiv.coe_addRight]
  simpa only [piece_cast,f,Complex.ofReal_sum,Complex.ofReal_mul] using
    congrArg Complex.ofReal (Spacing.oriented ev same ub eq ord inv)

theorem mixed_probe (ev : Even k) (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (eq : scans k x = scans k y) {f g h j : Steps n → ℂ}
    (u : Probe (light a x) (light a y) r f g) (v : Probe (light b x) (light b y) l h j)
    (cost : a*r + b*l ≤ k) : ∑ d, f d * h d = ∑ d, g d * j d := by
  apply v.weighted
  intro M hm
  simp only [mul_comm (f _),mul_comm (g _)]
  apply u.weighted
  intro L hl
  exact mixed_sum ev same ub eq M L (by
    rw [add_comm];exact (Nat.add_le_add (Nat.mul_le_mul_left _ hl)
      (Nat.mul_le_mul_left _ hm)).trans cost)

theorem mixed_closed (ev : Even k) (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (eq : scans k x = scans k y) {s : AddChar (Steps n) ℂ} {c d : ℂ}
    (u : Wave (light a x) (light a y) r s c)
    (v : Wave (light b x) (light b y) l (-s) d)
    (cost : a*r + b*l ≤ k) : c*d=1 := by
  unfold Wave at u v
  have e := mixed_probe ev same ub eq u v cost
  have h (i : Steps n) : s (-i) * (-s) (-i) = 1 := by
    rw [← AddChar.add_apply, add_neg_cancel, AddChar.zero_apply]
  have j (i : Steps n) : s (-i)*c*((-s) (-i)*d) = c*d := by
    rw [mul_mul_mul_comm,h,one_mul]
  simp only [j,h,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (Steps n) : ℂ) ≠ 0) (e.symm.trans (mul_one _).symm)

assert_kernel_only mixed_sum
assert_kernel_only mixed_probe
assert_kernel_only mixed_closed
#print axioms mixed_closed
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
