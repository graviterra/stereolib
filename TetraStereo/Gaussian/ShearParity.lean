import TetraStereo.Gaussian.ShearCuts

/-!
# Graviterra — a change of adapted basis invisible modulo two

Matching the reductions of the dual matrices suffices to compare score cuts.
The transition matrix is 1+2D, hence the coordinate discrepancy has the same
boundary-strip estimate used for the shear itself.
-/

noncomputable section
namespace Graviterra.Shear
open Matrix

abbrev Residue := Matrix Site Site (ZMod 2)

namespace Frame
variable {n m : ℕ}

def reduce (n : ℕ) : R (n+1) →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2^(n+1) by rw [pow_succ]; exact dvd_mul_left _ _) _

def parity (F : Frame (n+1)) : Residue := F.dual.map (reduce n)

lemma twice_of_zero (x : R (n+1)) (h : reduce n x = 0) :
    ∃ y : R (n+1), x = 2 * y := by
  have hd : 2 ∣ x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast (reduce n),ZMod.natCast_zmod_val]
    exact h
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [hk, Nat.cast_mul, Nat.cast_ofNat]

lemma close_of_parity (F G : Frame (n+1)) (h : F.parity = G.parity) :
    ∃ D, G.dual = close D * F.dual := by
  have hz (i j : Site) : reduce n ((G.dual - F.dual) i j) = 0 := by
    rw [sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun h.symm i) j
  choose d hd using fun i j => twice_of_zero _ (hz i j)
  let M : Mat (n+1) := Matrix.of d
  have he : G.dual - F.dual = (2 : R (n+1)) • M := by
    ext i j
    exact hd i j
  refine ⟨M * F.basis,?_⟩
  unfold close
  rw [add_mul, one_mul, smul_mul_assoc, Matrix.mul_assoc, F.right, mul_one,
    ← he, add_comm F.dual, sub_add_cancel]

theorem switch (F G : Frame (n+1)) (h : F.parity = G.parity)
    (s : Score) (t : ℝ) {x y : Stage (n+1) m}
    (hx : x ∈ (Adapted.mk F s t).upper) (hy : y ∈ (Adapted.mk F s t).upper)
    (e : (Adapted.mk F s t).record x = (Adapted.mk F s t).record y) :
    x-y ∈ (Adapted.mk G s t).upper := by
  let A : Adapted (n+1) m := ⟨F,s,t⟩
  obtain ⟨D,hD⟩ := close_of_parity F G h
  intro w hw
  change s.value w < t at hw
  change run m G.dual (read (n+1) m (x-y)) w = 0
  rw [hD, ← run_mul, run_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : n+1 ≤ (changed w v).card
  · rw [tp_far _ hv, zero_mul]
  have hh := s.value_le w v (le_of_not_ge hv)
  exact mul_eq_zero_of_right _ (A.safe_input hx hy e
    (hh.trans_lt (add_lt_add_left hw _)))

end Frame

#print axioms Frame.close_of_parity
#print axioms Frame.switch

end Graviterra.Shear
end
