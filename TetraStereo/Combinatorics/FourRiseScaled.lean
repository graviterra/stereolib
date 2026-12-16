import TetraStereo.Combinatorics.FourRiseResults

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

open Spacing
variable [NeZero n] {m s : ℕ} [NeZero m]

def spaced (m : ℕ) (tw : Bool) := sparse m (C.word tw)
def pattern (m : ℕ) : Finset (ZMod (m*n)) :=
  univ.image (fun i => embed m (C.probe i))

theorem scaled_absent (a : ZMod (m*n)) (d : (ZMod (m*n))ˣ) :
    ¬∀ i, C.spaced m true (a + embed m (C.probe i) * d.val) = true := by
  intro h
  let u := ZMod.unitsMap (dvd_mul_left n m) d
  let i := C.probe C.start
  obtain ⟨j,hj⟩ := positive (h C.start)
  let c := j-i*u.val
  have q : embed m c = a := by
    have z := reduce d c i
    change embed m (c+i*u.val) = _ at z
    rw [show c+i*u.val = j from sub_add_cancel _ _,hj] at z
    exact (add_right_cancel z).symm
  apply C.absent c u
  intro l
  have t := h l
  rw [← q,← reduce,spaced,inside] at t
  exact t

theorem scaled_missed : hitsUp (C.pattern m) (C.spaced m true) = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨i,hi⟩ := not_forall.mp (C.scaled_absent a u)
  have l : embed m (C.probe i) ∈ C.pattern m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  exact prod_eq_zero l (by simp [raw,step,hi])

theorem scaled_present : 0 < hitsUp (C.pattern m) (C.spaced m false) := by
  have nonneg (d a : ZMod (m*n)) : 0 ≤ allUp (C.pattern m) (step a d (C.spaced m false)) :=
    prod_nonneg fun i _ => by unfold raw;split <;> norm_num
  apply sum_pos' (fun d _ => sum_nonneg fun a _ => nonneg d a)
  refine ⟨1,(mem_generators _).mpr ⟨1,rfl⟩,sum_pos' (fun a _ => nonneg _ a) ?_⟩
  refine ⟨0,mem_univ _,?_⟩
  have t : allUp (C.pattern m) (step 0 1 (C.spaced m false)) = 1 := by
    apply prod_eq_one
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    simp [raw,step,probe,spaced,inside,enabled]
  rw [t];norm_num

theorem scaled_sep (even : Even s) (h : r ≤ s) :
    scans s (C.spaced m false) ≠ scans s (C.spaced m true) := by
  intro eq
  have a : wt (C.spaced m false) = wt (C.spaced m true) := by
    rw [wt_card,wt_card,spaced,spaced,same_size,same_size,size,size]
  have e : wt (C.spaced m false) ≠ wt (flip (C.spaced m false)) := by
    rw [wt_flip,wt_card,spaced,same_size,size]
    intro t
    have c : 2*r+2*r=m*n := by exact_mod_cast (eq_sub_iff_add_eq.mp t)
    have := C.room
    have := Nat.le_mul_of_pos_left n (NeZero.pos m)
    omega
  have l : (C.pattern m).card ≤ s := card_image_le.trans (by simpa using h)
  exact C.scaled_present.ne' ((occurrence even a e eq _ l).trans C.scaled_missed)

theorem scaled_lower (k : ℕ) (h : k < r) :
    record k (C.spaced m false) = record k (C.spaced m true) := by
  have a : wt (C.word false) = wt (C.word true) := by rw [wt_card,wt_card,size,size]
  have e : wt (C.word false) ≠ wt (flip (C.word false)) := by
    rw [wt_flip,wt_card,size]
    intro t
    have c : 2*r+2*r=n := by exact_mod_cast (eq_sub_iff_add_eq.mp t)
    have := C.room
    omega
  rw [complete_record]
  have eq := complete_record.mp (C.lower h)
  rcases Nat.even_or_odd k with even|⟨j,hj⟩
  · exact transport even a e eq
  rw [hj] at eq ⊢
  have ev : Even (2*j) := ⟨j,by omega⟩
  rw [parity ev] at eq ⊢
  exact transport ev a e eq

theorem scaled_threshold (e : Even s) (a : r ≤ s) (b : s ≤ r+1) :
    Threshold s (C.spaced m false) (C.spaced m true) := by
  have all (k : ℕ) : record k (C.spaced m false) = record k (C.spaced m true) ↔ k < s := by
    constructor
    · intro eq
      by_contra! ge
      exact C.scaled_sep e a (project_scans ge (complete_record.mp eq))
    intro lt
    by_cases t : k < r
    · exact C.scaled_lower k t
    have u : k+1 = s := by omega
    have pos : 0 < k := by have := C.many;omega
    have even : Even (k-1) := by
      obtain ⟨j,hj⟩ := e
      exact ⟨j-1,by omega⟩
    have z := (parity even).mpr (complete_record.mp
      (C.scaled_lower (m := m) (k-1) (by omega)))
    rw [Nat.sub_add_cancel pos] at z
    exact complete_record.mpr z
  refine ⟨fun h => C.scaled_sep e a (view_eq h _),all,?_⟩
  intro k hk ev
  rw [one_arity ev hk,← complete_record,all]

assert_kernel_only scaled_threshold

end Chart

end Rise

end
end TetraStereo.Four
