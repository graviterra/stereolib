import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackBound

/-! # Pauli branch laws are invariant under relabeling and row phases -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Feedback

theorem matched {a : Bra} {c : Tri} {F : Bool → Bra}
    (q : OnAxis a c) (f : Frame F) (p : ∀ z, OnAxis (F z) c) :
    ∃ z, ket a = ket (F z) := by
  have m : ∃ z, direction a = direction (F z) := by
    by_contra! h
    have e (z) : direction (F z) = flip (direction a) := by
      rcases q.2 with u|u <;> rcases (p z).2 with v|v
      · exact (h z (u.trans v.symm)).elim
      · rw [u,v]
      · rw [u,v,flip_twice]
      exact (h z (u.trans v.symm)).elim
    have d : inner (direction a) (direction a) = 1 := by
      have r := weighted a
      rw [q.1] at r
      linarith
    have t := f.center_direction (direction a)
    norm_num [Centered,e,d,fun z => (p z).1] at t
  obtain ⟨z,e⟩ := m
  refine ⟨z,?_⟩
  rw [ket_raw,ket_raw,←scale_spin,←scale_spin,q.1,(p z).1,e]

theorem law_match {F G : Site → Bool → Bra} {y z : Site → Bool}
    (h : ∀ i, ket (F i (y i)) = ket (G i (z i))) (b : Bool) : law F b y = law G b z := by
  have x (u v : Site → Bool) :
      conj (pulse F u y) * pulse F v y = conj (pulse G u z) * pulse G v z := by
    simp only [pulse,map_prod,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm,mul_comm (conj (G _ _ _))]
    exact congrArg (fun t => t (v i) (u i)) (h i)
  have formula (H : Site → Bool → Bra) (t : Site → Bool) :
      law H b t = ∑ s ∈ ({t} : Finset (Site → Bool)),
        Complex.normSq (synthesis H selected (fun i => coefficient b i.1) s) := by
    rw [sum_singleton,law,observed_sum]
    rfl
  apply Complex.ofReal_injective
  rw [formula,formula,synthesis_square,synthesis_square]
  simp only [sum_singleton,x]

theorem transfer {F G : Site → Bool → Bra} {C : Site → Tri} {r : Bool}
    (p : Palette F C) (q : Palette G C) (s : Separated r (law G false) (law G true)) :
    Separated r (law F false) (law F true) := by
  intro y
  choose z e using fun i => matched (p.pin i (y i)) (q.frame i) (q.pin i)
  rw [law_match e,law_match e]
  exact s z

assert_kernel_only matched
assert_kernel_only law_match
assert_kernel_only transfer

end Feedback

end
end TetraStereo.Clar.Hidden
