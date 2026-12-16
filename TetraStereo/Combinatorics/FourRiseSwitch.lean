import TetraStereo.Combinatorics.FourRiseEdges

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

def switch (cut i : Fin r) (b : Bool) : Bool := if i.val ≤ cut.val then !b else b

def scale (cut j : Fin r) : ZMod (C.p j) := if j.val ≤ cut.val then -1 else 1

theorem scale_unit (cut : Fin r) :
    ∃ d : (ZMod n)ˣ, ∀ i, C.π i d.val = C.scale cut i := by
  obtain ⟨x,e⟩ := C.onto (C.scale cut)
  have sq : x*x = 1 := by
    apply C.inj
    intro i
    rw [map_mul,map_one,e,scale]
    split <;> simp
  exact ⟨⟨x,x,sq,sq⟩,e⟩

theorem change_sign (cut j : Fin r) (b : Bool) :
    C.signAt j b * C.scale cut j = C.signAt j (switch cut j b) := by
  unfold signAt scale switch
  by_cases h : j.val ≤ cut.val <;> cases b <;> simp [h]

theorem gluing (cut i : Fin r) (h : i ≠ cut) (b : Bool) :
    switch cut (C.next i) (C.other false i b) = C.other true i (switch cut i b) := by
  have e : i.val ≠ cut.val := fun a => h (Fin.ext a)
  simp only [switch,other,Bool.false_eq_true,false_and,if_false,true_and,C.last_val,
    C.next_val]
  split_ifs <;> first | rfl | omega | simp

theorem shifted (cut : Fin r) (d : (ZMod n)ˣ) (s : ∀ i, C.π i d.val = C.scale cut i)
    (i : Fin r) (ne : i ≠ cut) (b : Bool) :
    C.site false i b * d.val = C.site true i (switch cut i b) := by
  apply C.inj
  intro j
  rw [map_mul,s]
  by_cases e : j = i
  · subst j
    rw [at_self,at_self,change_sign]
  by_cases a : j = C.next i
  · subst j
    rw [at_next,at_next,change_sign,C.gluing cut i ne]
  simp [coord,rowVec,e,a]

/-- Switching a prefix moves the defect to any prescribed edge. -/
def mobile : Mobile r (C.word false) (C.word true) where
  color := C.color
  stable := C.stable_color
  avoid := by
    intro cut
    obtain ⟨d,s⟩ := C.scale_unit cut
    refine ⟨d,?_⟩
    intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [mem,mem]
    constructor
    · rintro ⟨i,b,rfl⟩
      rw [C.class_of (C.block_site _ _ _)] at hx
      exact ⟨_,_,(C.shifted cut d s i hx b).symm⟩
    rintro ⟨i,b,t⟩
    have q := C.class_of (C.block_site true i b)
    rw [t,C.stable_color] at q
    have ne : i ≠ cut := q ▸ hx
    have inv : switch cut i (switch cut i b) = b := by
      unfold switch;split <;> simp
    refine ⟨i,switch cut i b,?_⟩
    apply d.mulRight.injective
    change C.site false i (switch cut i b) * d.val = x * d.val
    rw [C.shifted cut d s i ne,inv,t]

theorem lower [NeZero n] {k : ℕ} (lt : k < r) :
    record k (C.word false) = record k (C.word true) :=
  C.mobile.records lt

assert_kernel_only lower

end Chart

end Rise

end
end TetraStereo.Four
