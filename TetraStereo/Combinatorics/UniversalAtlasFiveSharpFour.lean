import TetraStereo.Combinatorics.UniversalAtlasSigns

/-!
# On four sites shared signs carry no additional information

Choose a representative pose for each unordered set of at most four
labels, once per set. A quadruple with four distinct labels that is
visible in such a set uses that whole set. A repeated-label quadruple
has zero volume under every pose. Consequently one can always share
all orientation bits at this radius.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

open HexagonStrip
variable {I : Type} {D : I → I → ℝ} {cs : List (Constraint I)}

theorem oriented_four_iff : (∃ b, Oriented D cs b 4) ↔ AtMost D cs 4 := by
  classical
  refine ⟨fun ⟨_,h⟩ => h.forget,?_⟩
  intro h
  have pick (s : Finset I) : ∃ p : I → V, s.card ≤ 4 →
      TableOn D p s.toList ∧ Set.InjOn p {i | i ∈ s.toList} ∧
        ∀ c ∈ cs, support c ⊆ s.toList → c.Holds p := by
    by_cases size : s.card ≤ 4
    · obtain ⟨p,ok⟩ := h s.toList (by simpa using size)
      exact ⟨p,fun _ => ok⟩
    exact ⟨0,fun le => (size le).elim⟩
  choose v hv using pick
  refine ⟨fun q => decide (0 < volume (v (labels q).toFinset) q),?_⟩
  intro xs size
  have le := (List.toFinset_card_le xs).trans size
  obtain ⟨tab,inj,ok⟩ := hv xs.toFinset le
  refine ⟨v xs.toFinset,?_,?_,?_,?_⟩
  · exact fun i hi j hj => tab i (by simpa using hi) j (by simpa using hj)
  · simpa using inj
  · exact fun c hc sub => ok c hc (fun i hi => by simpa using sub hi)
  intro q seen
  simp only [Codes]
  by_cases independent : Function.Injective q
  · have sub : (labels q).toFinset ⊆ xs.toFinset := fun i hi =>
      List.mem_toFinset.mpr (seen (List.mem_toFinset.mp hi))
    have len : (labels q).toFinset.card = 4 :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange 4).map independent)).trans
        (labels_length q)
    rw [Finset.eq_of_subset_of_card_le sub (le.trans_eq len.symm)]
  have flat (p : I → V) : volume p q = 0 := by
    by_contra nz
    exact independent (volume_injective p nz)
  rw [flat,flat]

assert_kernel_only oriented_four_iff

end TetraStereo.Combinatorics.UniversalStereo.Atlas
