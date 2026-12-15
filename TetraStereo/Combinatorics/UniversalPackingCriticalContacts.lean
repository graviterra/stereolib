import TetraStereo.Combinatorics.UniversalPackingCriticalFrame

/-!
# Seven sites force an exact angular tolerance

The central sites are P,Q. Their respective outer sites are A,A' and
B,B'. The central bridge M touches A and B. All hypotheses refer only
to intersite distances, with no assumed coordinates or symmetry.
The conclusion is conditional on these active contacts.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Contacts (w : ℝ) (P Q A A' B B' M : V) : Prop where
  pq : ‖P-Q‖^2 = spanSq w
  aq : ‖A-Q‖^2 = spanSq w-w
  aq' : ‖A'-Q‖^2 = spanSq w-w
  pb : ‖P-B‖^2 = spanSq w-w
  pb' : ‖P-B'‖^2 = spanSq w-w
  ab : ‖A-B‖^2 = spanSq w
  ab' : ‖A-B'‖^2 = spanSq w
  a'b : ‖A'-B‖^2 = spanSq w
  a'b' : ‖A'-B'‖^2 = spanSq w
  pa : ‖P-A‖^2 = 1
  pa' : ‖P-A'‖^2 = 1
  qb' : ‖Q-B'‖^2 = 1
  pm : ‖P-M‖^2 = 1
  qm : ‖Q-M‖^2 = 1
  am : ‖A-M‖^2 = 1
  bm : ‖B-M‖^2 = 1
  distinct : A' ≠ A

private theorem rectangle (a b c d : V) :
    ⟪a-b,c-d⟫_ℝ = (‖a-d‖^2+‖b-c‖^2-‖a-c‖^2-‖b-d‖^2)/2 := by
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real]
  ring

variable {w : ℝ} {P Q A A' B B' M : V}

theorem Contacts.frame (h : Contacts w P Q A A' B B' M) :
    Frame w (‖Q-B‖^2) (Q-P) (A-P) (B-Q) (B'-Q) (M-P) (A'-A) := by
  have qp := (congrArg (fun x : ℝ => x^2) (norm_sub_rev Q P)).trans h.pq
  have qa := (congrArg (fun x : ℝ => x^2) (norm_sub_rev Q A)).trans h.aq
  have ap := (congrArg (fun x : ℝ => x^2) (norm_sub_rev A P)).trans h.pa
  have ap' := (congrArg (fun x : ℝ => x^2) (norm_sub_rev A' P)).trans h.pa'
  have bp := (congrArg (fun x : ℝ => x^2) (norm_sub_rev B P)).trans h.pb
  have bq : ‖B-Q‖^2 = ‖Q-B‖^2 := by rw [norm_sub_rev]
  have bq' := (congrArg (fun x : ℝ => x^2) (norm_sub_rev B' Q)).trans h.qb'
  have mp := (congrArg (fun x : ℝ => x^2) (norm_sub_rev M P)).trans h.pm
  constructor
  · rw [real_inner_self_eq_norm_sq,qp]
  · rw [real_inner_self_eq_norm_sq,ap]
  · rw [real_inner_self_eq_norm_sq,bq]
  · rw [real_inner_self_eq_norm_sq,bq']
  · rw [real_inner_self_eq_norm_sq,mp]
  · rw [rectangle,qp,h.pa,qa,sub_self,norm_zero]; ring
  · rw [rectangle,h.pb,h.pq,sub_self,norm_zero]; ring
  · rw [rectangle,h.pb',h.qb',h.pq,sub_self,norm_zero]; ring
  · rw [rectangle,qp,h.pm,h.qm,sub_self,norm_zero]; ring
  · rw [rectangle,h.aq,h.pb,h.ab,h.pq]; ring
  · rw [rectangle,h.aq,h.pb',h.ab',h.pq]; ring
  · rw [rectangle,ap,h.pm,h.am,sub_self,norm_zero]; ring
  · rw [rectangle,bp,h.qm,h.bm,qp]; ring
  · exact sub_ne_zero.mpr h.distinct
  · rw [rectangle,ap',h.aq,h.aq',ap]; ring
  · rw [rectangle,h.aq',h.ab,h.a'b,h.aq]; ring
  · rw [rectangle,h.aq',h.ab',h.a'b',h.aq]; ring

/-- The inferred length does not need all seven contacts on the sides.
Its decisive equation is the determinant of the bridge triangle. -/
theorem Contacts.recover (h : Contacts w P Q A A' B B' M)
    (hw : 0 ≤ w) (h1 : w < 1) (sep : 1 ≤ ‖Q-B‖) :
    ‖Q-B‖^2 = 92/27 ∧ w = width ∧ w/4 = delta := by
  have ht : w^2 < ‖Q-B‖^2 := by nlinarith
  obtain ⟨t,e⟩ := h.frame.recover ⟨hw,h1.le⟩ ht
  exact ⟨t,e,by rw [e,delta]⟩

assert_kernel_only Contacts.frame
assert_kernel_only Contacts.recover
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
