import TetraStereo.Combinatorics.FourEmbed

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Spacing
variable {n m k : ℕ} [NeZero n] [NeZero m] {w v : ZMod n → Bool}

theorem equivariant (x : ZMod n → Bool) (a : ZMod n) (d : (ZMod (m*n))ˣ) :
    sparse m (step a (ZMod.unitsMap (dvd_mul_left n m) d) x) =
    step (embed m a) d (sparse m x) := by
  funext i
  by_cases h : ∃ j : ZMod n, embed m j = i
  · obtain ⟨j,rfl⟩ := h
    rw [inside]
    unfold step
    rw [← reduce,inside]
  have out : ¬∃ j : ZMod n, embed m j = embed m a + i*d.val := by
    rintro ⟨j,e⟩
    let u := ZMod.unitsMap (dvd_mul_left n m) d
    obtain ⟨b,t⟩ := (gridPerm a u).surjective j
    change a+b*u.val = j at t
    apply h
    refine ⟨b,?_⟩
    rw [← t,reduce] at e
    exact d.mulRight.injective (add_left_cancel e)
  rw [sparse,dif_neg h,step,sparse,dif_neg out]

/-- On a fixed unbalanced weight layer the global count chooses a color.
    Thus even-order blind data already determine affine-only tests of that order. -/
theorem oriented (even : Even k) (same : wt w = wt v) (unbal : wt w ≠ wt (flip w))
    (eq : scans k w = scans k v) {f : Scalar n} (ord : Order raw k f)
    (aff : ∀ a (d : (ZMod n)ˣ) x, f (step a d x) = f x) : f w = f v := by
  let g := fun x => f x * (wt x - wt (flip w))
  have hg : Order raw (k+1) g :=
    ord.mul (wt_order.sub ((Order.const _).raise (by decide)))
  have a := unit_pool ((parity even).mpr eq) hg
  have formula (x : ZMod n → Bool) (h : wt x = wt w) :
      ∑ d ∈ generators n, pooled g x d =
        ((generators n).card * (n:ℝ) * (wt w - wt (flip w))) * f x := by
    have b : ∑ d ∈ generators n, pooled g x d =
        ∑ _d ∈ generators n, ∑ _a : ZMod n, f x * (wt w - wt (flip w)) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
      refine sum_congr rfl fun i _ => ?_
      simp only [g,wt_flip,wt_step,h,aff,sub_self,mul_zero,add_zero]
    rw [b]
    simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    ring
  rw [formula w rfl,formula v same.symm] at a
  have pos : 0 < (generators n).card :=
    card_pos.mpr ⟨1,(mem_generators _).mpr ⟨1,rfl⟩⟩
  exact mul_left_cancel₀ (mul_ne_zero (by have := NeZero.pos n; positivity)
    (sub_ne_zero.mpr unbal)) a

/-- Uniformly spacing the sites and filling the gaps by zeros preserves
    indistinguishability, at every even order, on every unbalanced layer.
    The spacing factor need not be coprime to the original length. -/
theorem transport (even : Even k) (same : wt w = wt v) (unbal : wt w ≠ wt (flip w))
    (eq : scans k w = scans k v) : scans k (sparse m w) = scans k (sparse m v) := by
  rw [equivalence]
  intro f ord stable
  apply oriented even same unbal eq (restricted ord)
  intro a d x
  obtain ⟨r,rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_left n m) d
  rw [equivariant,stable.affine]

assert_kernel_only transport
end Spacing

end
end TetraStereo.Four
