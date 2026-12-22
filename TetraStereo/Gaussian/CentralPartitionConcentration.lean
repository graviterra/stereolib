import TetraStereo.Gaussian.CentralPartitionPeak
import TetraStereo.Gaussian.CentralPartitionAtom
import TetraStereo.Gaussian.ScalarColumnDegree
import TetraStereo.Gaussian.ScalarRealLaw

/-!
# Graviterra — concentration of the real degree law

Take a subfield B of named central scalars and suppose invariant unary
labels split centrally. Write d for the largest missing scalar mass of
a central graph. Test any scalar with an arithmetic graph preserving
the old diagram. In the B-algebraic case its real degree law has mass
at least 1−d at its ordinary algebraic degree. In the B-transcendental
case the entire finite law has mass at most d. The same d works for
uncountable families without pointwise representatives.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  {A : Set (Space S)} {K U : Space S →+ Space S} {q : B → Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (split : Events D) (named : ∀ b : B, Central D (f b.val))
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c))) (keep : Preserves D (f c))

omit [Module ℚ (Space S)] in
include hd in
theorem Best.balance (h : Best D f B A K U q) :
    (ranked S).G.r A + (ranked S).G.r (residual q) = 1 := by
  rw [h.bad]
  exact retract_rank (ranks S) (T := K) ⟨hd h.good.old,h.good.into,h.good.fixes⟩

include hd cl lin split named

section
include hc keep

theorem Best.slope_le (h : Best D f B A K U q)
    (ind : LinearIndependent B (fun i : Fin (n+1+1) => c ^ i.val)) :
    ScalarIteration.slope D (f c) n ≤ (ranked S).G.r (residual q) := by
  obtain ⟨P,hp,e,a⟩ := h.peak hd cl lin split named hc keep ind
  exact (upper_slope hd cl lin hc hp e).trans
    (by linarith only [a,unit_size hc (hd hp),h.balance hd])

theorem Best.infinite (h : Best D f B A K U q) (tr : Transcendental B c) :
    (History.law D (f c) hd cl keep).real univ ≤ (ranked S).G.r (residual q) := by
  have z : (⨆ n, ScalarIteration.slope D (f c) n) ≤ (ranked S).G.r (residual q) :=
    ciSup_le fun n => h.slope_le hd cl lin split named hc keep (independent_of_transcendental tr _)
  have e := History.infinity hd cl lin hc keep
  change 1 - (⨆ n, ScalarIteration.slope D (f c) n) = _ at e
  exact (sub_right_inj.mp e).symm.trans_le z

theorem Best.atom (h : Best D f B A K U q) (alg : IsAlgebraic B c) :
    1 - (ranked S).G.r (residual q) ≤
      (History.law D (f c) hd cl keep).real {((minpoly B c).natDegree : ℝ)} := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp alg)).ne'
  have ind := independent_of_lt (show d < (minpoly B c).natDegree by rw [e]; exact Nat.lt_succ_self d)
  obtain ⟨P,hp,k,a⟩ := h.peak hd cl lin split named hc keep ind
  have b := min_recurrence alg
  rw [e] at b
  obtain ⟨b,r⟩ := b
  rw [e,Nat.cast_succ]
  exact (show 1 - (ranked S).G.r (residual q) ≤ rank (fibre P) by
    linarith only [a,h.balance hd]).trans
      (recurrence_atom hd cl lin hc keep hp k (fun i => (named i).old) r)

end

theorem concentration :
    ∃ d : ℝ, IsGreatest {z : ℝ | ∃ T : Space S →+ Space S, Central D T ∧
      z = 1 - ∑' b : B, mass (ranked S) f T b} d ∧
    ∀ c : E, (ambient S).alg.has (ScalarTerms.graph (f c)) →
      ∀ keep : Preserves D (f c),
        (IsAlgebraic B c → 1-d ≤
          (History.law D (f c) hd cl keep).real {((minpoly B c).natDegree : ℝ)}) ∧
        (Transcendental B c → (History.law D (f c) hd cl keep).real univ ≤ d) := by
  have meets : Meets D := closed_meets hd cl lin
  obtain ⟨A,K,U,q,h⟩ := universal_graph hd split meets named (closed_binary hd cl lin)
  exact ⟨_,h.maximum split meets named (ranks S) hd,fun _ hx a =>
    ⟨h.atom hd cl lin split named hx a,h.infinite hd cl lin split named hx a⟩⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Best.balance
#print axioms Graviterra.CentralPartition.Best.slope_le
#print axioms Graviterra.CentralPartition.Best.infinite
#print axioms Graviterra.CentralPartition.Best.atom
#print axioms Graviterra.CentralPartition.concentration
