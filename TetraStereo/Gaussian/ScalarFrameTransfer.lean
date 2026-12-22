import TetraStereo.Gaussian.ScalarFrameColumns
import TetraStereo.Gaussian.ScalarLocalSelected
import TetraStereo.Gaussian.ScalarRealLaw

/-!
# Graviterra — the real law is unchanged on intermediate diagrams

Compare a diagram that contains the shared rational tests with the
full diagram. The operator must have an arithmetic graph and preserve
the full diagram. No extra invariance is required of the intervening
predicates. This includes the bare componentwise family.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {X : V I u hu →+ V I u hu}

structure View (D : Old (V I u hu)) : Prop extends Selection D where
  above : ScalarJoint.Contains (shared u hu I) D

theorem shared_view : View (shared u hu I) :=
  ⟨choose_tests u hu _ _,fun {_} [_] {_} h => h⟩

theorem bare_view : View (bare I u hu) :=
  ⟨bare_selection I u hu,fun {_} [_] {_} => selected_le u hu _ _⟩

theorem full_view : View (observed I u hu) :=
  ⟨⟨fun {_} [_] {_} h => h,(contains_observed I u hu).linear,
     (contains_observed I u hu).rankClosed⟩,fun {_} [_] {_} => below u hu⟩

namespace View
variable {D : Old (V I u hu)} (s : View D)
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (p : Preserves (observed I u hu) X)
include s

theorem keeps (p : Preserves (observed I u hu) X) : Preserves D X :=
  fun {_} [_] {_} h => p (s.sub h)

theorem arithmetic : InAmbient (ambient (model I u hu)) D := s.experiment_sub.old

theorem graphs {T : V I u hu → V I u hu} (h : Uniform T) :
    D.has (ScalarTerms.graph T) ↔ (observed I u hu).has (ScalarTerms.graph T) :=
  ⟨s.sub,fun a => s.above ((graph_iff u hu h).mp a)⟩

include hx p

theorem curve_eq : History.curve D X = History.curve (observed I u hu) X := by
  have b : View (observed I u hu) := full_view
  have k : Preserves D X := s.keeps p
  funext q
  rcases le_total q 1 with h|h
  · rw [History.vanish s.arithmetic s.closed k _ h,History.vanish b.arithmetic b.closed p _ h]
  obtain ⟨n,t,ht,rfl⟩ := History.split_length h
  apply le_antisymm
  · exact (History.upper_iff s.arithmetic s.closed hx k ht).mpr
      fun _ a => History.test_le b.arithmetic b.closed hx p ht (s.sub a)
  apply (History.upper_iff b.arithmetic b.closed hx p ht).mpr
  intro P hp
  have f := History.per_input hx ht s.arithmetic s.closed k (s.above (repeat_old hp))
  rw [repeat_profit (uniform_of_preserves u hu p) hx (b.arithmetic hp)] at f
  exact le_of_mul_le_mul_left f (by positivity)

theorem law_eq :
    History.law D X s.arithmetic s.closed (s.keeps p) =
      History.law (observed I u hu) X (experiment I u hu).old
        (contains_observed I u hu).rankClosed p := by
  have f := History.real_law s.arithmetic s.closed (s.keeps p)
  rw [s.curve_eq hx p] at f
  exact f.unique (History.real_law _ _ p)

theorem rate_eq : rate D X = rate (observed I u hu) X := by
  have b : View (observed I u hu) := full_view
  have f (q : ℝ) : q * rate D X ≤ 1 ↔ q * rate (observed I u hu) X ≤ 1 := by
    rw [← History.cutoff s.arithmetic s.closed hx (s.keeps p) s.linear s.admissible_shear,
        ← History.cutoff b.arithmetic b.closed hx p b.linear b.admissible_shear,s.curve_eq hx p]
  have aux {a b : ℝ} (ha : 0 ≤ a) (e : ∀ q, q*a ≤ 1 ↔ q*b ≤ 1) : b ≤ a := by
    by_contra! h
    have k : 0 < a+b := by linarith only [ha,h]
    have c := e (2/(a+b))
    rw [div_mul_eq_mul_div,div_le_iff₀ k,div_mul_eq_mul_div,div_le_iff₀ k] at c
    have d := c.mp (by linarith only [h])
    linarith only [d,h]
  exact le_antisymm (aux (rate_nonneg b.arithmetic hx) fun q => (f q).symm)
    (aux (rate_nonneg s.arithmetic hx) f)

#print axioms graphs
#print axioms curve_eq
#print axioms law_eq
#print axioms rate_eq

end View
end Graviterra.Gaussian.Fold
end
