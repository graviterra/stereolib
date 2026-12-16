import TetraStereo.Combinatorics.FourRiseTwist

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

variable {n r k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def hitsUp (A : Finset (ZMod n)) (w : ZMod n → Bool) :=
  ∑ d ∈ generators n, ∑ a, allUp A (step a d w)

/-- The linear weight factor cancels the wrong color. On an unbalanced
    layer this removes color uncertainty at no extra even measurement order. -/
theorem occurrence (even : Even k) (same : wt w = wt v) (unbal : wt w ≠ wt (flip w))
    (eq : scans k w = scans k v) (A : Finset (ZMod n)) (l : A.card ≤ k) :
    hitsUp A w = hitsUp A v := by
  let g := fun x => allUp A x * (wt x - wt (flip w))
  have hg : Order raw (k+1) g :=
    ((match_order A).raise l).mul (wt_order.sub ((Order.const _).raise (by decide)))
  have a := unit_pool ((parity even).mpr eq) hg
  have formula (x : ZMod n → Bool) (h : wt x = wt w) :
      ∑ d ∈ generators n, pooled g x d = hitsUp A x * (wt w - wt (flip w)) := by
    rw [hitsUp,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
    rw [pooled,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [g,wt_flip,wt_step,h,sub_self,mul_zero,add_zero]
  rw [formula w rfl,formula v same.symm] at a
  exact mul_right_cancel₀ (sub_ne_zero.mpr unbal) a

namespace Chart
variable (C : Chart r n)

def shape := univ.image C.probe

theorem missed : hitsUp C.shape (C.word true) = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨i,hi⟩ := not_forall.mp (C.absent a u)
  have l : C.probe i ∈ C.shape := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  exact prod_eq_zero l (by simp [raw,step,hi])

theorem present : 0 < hitsUp C.shape (C.word false) := by
  have nonneg (d a : ZMod n) : 0 ≤ allUp C.shape (step a d (C.word false)) :=
    prod_nonneg fun i _ => by unfold raw;split <;> norm_num
  apply sum_pos' (fun d _ => sum_nonneg fun a _ => nonneg d a)
  refine ⟨1,(mem_generators _).mpr ⟨1,rfl⟩,sum_pos' (fun a _ => nonneg _ a) ?_⟩
  refine ⟨0,mem_univ _,?_⟩
  have t : allUp C.shape (step 0 1 (C.word false)) = 1 := by
    apply prod_eq_one
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    simp [raw,step,probe,enabled]
  rw [t];norm_num

theorem separates (even : Even k) (h : r ≤ k) :
    scans k (C.word false) ≠ scans k (C.word true) := by
  intro eq
  have a : wt (C.word false) = wt (C.word true) := by rw [wt_card,wt_card,size,size]
  have e : wt (C.word false) ≠ wt (flip (C.word false)) := by
    rw [wt_flip,wt_card,size]
    intro t
    have c : 2*r+2*r=n := by exact_mod_cast (eq_sub_iff_add_eq.mp t)
    have := C.room
    omega
  have l : C.shape.card ≤ k := card_image_le.trans (by simpa using h)
  exact C.present.ne' ((occurrence even a e eq _ l).trans C.missed)

assert_kernel_only separates
end Chart

end Rise

end
end TetraStereo.Four
