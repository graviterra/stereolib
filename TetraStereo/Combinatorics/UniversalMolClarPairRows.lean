import TetraStereo.Combinatorics.UniversalMolClarPeeling

/-! # Exact pair rows for facial comparisons -/
namespace TetraStereo.Clar.Hex
open Finset Equiv Matching
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {a : Chart E} {P Q : Drawing E}

theorem peel (a : Chart E) (p : Point) (P : Drawing E) (S : Finset I) :
    ∃ c : I → Bool, (∀ i, Triangle p (a.R i) → c i = false) ∧
      ∀ T : Drawing E, (∀ j, P.val.symm (T.val j) ∈ S ↔ j ∈ S) →
      (∀ j ∈ S, c (P.val.symm (T.val j)) = c j) →
      ∀ j ∈ S, ¬Triangle p (a.R j) → P.val j = T.val j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ j ∈ S, Triangle p (a.R j)
    · exact ⟨fun _ => false,fun _ _ => rfl,fun _ _ _ j hj n => (n (h j hj)).elim⟩
    push Not at h
    obtain ⟨k,hk,out⟩ := h
    obtain ⟨i,hi,ni,ex⟩ := extreme hk out
    obtain ⟨c,face,unique⟩ := ih (S.erase i) (erase_ssubset hi)
    obtain ⟨b,hb⟩ := restrict_choice ex P c
    refine ⟨fun j => if j = i then b else c j,?_,?_⟩
    · intro j hj
      exact (if_neg (show j ≠ i from fun e => ni (e ▸ hj))).trans (face j hj)
    intro T st eq
    have fixi : P.val i = T.val i := by
      by_contra n
      have u : P.val.symm (T.val i) ≠ i := by
        intro f
        exact n ((congrArg P.val f.symm).trans (P.val.apply_symm_apply _))
      exact hb T st hi n (by simpa [u] using eq i hi)
    have ne (j) : P.val.symm (T.val j) = i ↔ j = i := by
      rw [Equiv.symm_apply_eq,fixi,Equiv.apply_eq_iff_eq]
    have st' (j) : P.val.symm (T.val j) ∈ S.erase i ↔ j ∈ S.erase i := by
      simp only [mem_erase,Ne,ne,st]
    have eq' (j) (hj : j ∈ S.erase i) : c (P.val.symm (T.val j)) = c j := by
      obtain ⟨nj,hj⟩ := mem_erase.mp hj
      simpa [ne,nj] using eq j hj
    intro j hj nj
    by_cases f : j = i
    · exact f.symm ▸ fixi
    exact unique T st' eq' j (mem_erase.mpr ⟨f,hj⟩) nj

variable [Fintype I]

theorem pair_row (s : FaceStep a P Q) :
    ∃ z, ∀ T : Drawing E, fits T.val z ↔ T = P ∨ T = Q := by
  obtain ⟨ne,p,hp⟩ := s
  obtain ⟨c,f,uniq⟩ := peel a p P univ
  have off : Off (triangle a p) P Q := by
    intro i h
    by_contra n
    exact h (mem_filter.mpr ⟨mem_univ _,hp i (Ne.symm n)⟩)
  let z := make P.val (c ∘ P.val.symm)
  have test (T : Drawing E) : fits T.val z ↔ ∀ i, c (P.val.symm (T.val i)) = c i := by
    simp [z,make,fits]
  refine ⟨z,fun T => (test T).trans ⟨?_,?_⟩⟩
  · intro ok
    apply two_only a (triangle_small a p) off ne
    exact fun i hi => uniq T (by simp) (fun j _ => ok j) i (mem_univ _)
      (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  · rintro (e|e) i <;> subst T
    · simp
    · by_cases e : Q.val i = P.val i
      · simp [e]
      have m := (stable_off off i).mpr (mem_filter.mpr ⟨mem_univ _,hp i e⟩)
      exact (f _ (mem_filter.mp m).2).trans (f _ (hp i e)).symm

theorem pair_value (s : FaceStep a P Q) :
    ∃ z, ∀ a : Coeff E, signal E a z = a P + a Q := by
  obtain ⟨z,hz⟩ := pair_row s
  refine ⟨z,fun a => ?_⟩
  rw [signal_apply,← sum_filter]
  have h : (univ.filter fun T : Drawing E => fits T.val z) = {P,Q} := by
    ext; simp [hz]
  rw [h,sum_insert (by simpa using s.1),sum_singleton]

assert_kernel_only pair_row
assert_kernel_only pair_value
end
end TetraStereo.Clar.Hex
