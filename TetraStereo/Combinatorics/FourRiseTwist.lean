import TetraStereo.Combinatorics.FourRiseTranslate

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

/-- On every ordinary edge the multipliers must have the same sign at
    both ends. The closing edge requires opposite signs. -/
theorem force (d : (ZMod n)ˣ) (i : Fin r)
    (hit : C.word true (C.probe i * d.val) = true) :
    ∃ b, C.π i d.val = C.signAt i b ∧
      C.π (C.next i) d.val = C.signAt (C.next i) (if i = C.last then !b else b) := by
  obtain ⟨j,b,h⟩ := (C.mem _ _).mp hit
  have box := (C.block_mul i (C.probe i) d).mpr (C.block_site _ _ _)
  rw [← h] at box
  have eq := C.disjoint box (C.block_site _ _ _)
  subst j
  refine ⟨b,?_,?_⟩
  · have u := congrArg (C.π i) h
    rw [probe,map_mul,at_self,at_self,show C.signAt i true = 1 by rfl,one_mul] at u
    exact u.symm
  have u := congrArg (C.π (C.next i)) h
  rw [probe,map_mul,at_next,at_next,
    show C.signAt (C.next i) (C.other false i true) = -1 by rfl,neg_one_mul] at u
  rw [← neg_eq_iff_eq_neg.mpr u]
  cases b <;> by_cases e : i = C.last <;> simp [signAt,other,e]

theorem sign_inj (i : Fin r) : Function.Injective (C.signAt i) := by
  intro u v h
  cases u <;> cases v
  · rfl
  · exact (C.signs i h.symm).elim
  · exact (C.signs i h).elim
  rfl

theorem inconsistent (b : Fin r → Bool)
    (h : ∀ i, b (C.next i) = if i = C.last then !(b i) else b i) : False := by
  have eq (t : ℕ) (ht : t < r) : b ⟨t,ht⟩ = b C.start := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let j : Fin r := ⟨t,by omega⟩
      have e : C.next j = ⟨t+1,ht⟩ := by rw [next,dif_pos (show j.val+1 < r from ht)]
      have z := h j
      rw [e,if_neg (by rw [last_val];exact Nat.ne_of_lt ht)] at z
      exact z.trans (ih _)
  have a := h C.last
  rw [if_pos rfl,eq _ (C.next C.last).isLt,eq _ C.last.isLt] at a
  cases t : b C.start <;> simp [t] at a

/-- A single r-site shape has a unit-step occurrence in the straight ring
    and no unit-step occurrence anywhere in the twisted ring. -/
theorem absent (a : ZMod n) (d : (ZMod n)ˣ) :
    ¬ ∀ i, C.word true (a+C.probe i*d.val) = true := by
  intro h
  have z := C.pin a d h
  subst a
  simp only [zero_add] at h
  choose b left right using fun i => C.force d i (h i)
  apply C.inconsistent b
  intro i
  exact C.sign_inj _ ((left _).symm.trans (right i))

assert_kernel_only absent

end Chart

end Rise

end
end TetraStereo.Four
