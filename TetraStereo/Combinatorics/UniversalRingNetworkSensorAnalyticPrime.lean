import TetraStereo.Combinatorics.UniversalRingNetworkSensorAnalyticComparison
import TetraStereo.Combinatorics.UniversalRingNetworkSensorKernel

/-!
# The polynomial identities of an analytic branch

At any parameter in the branch, the ideal of local polynomial identities
is prime. It equals the ideal of global identities of this same branch.
Thus the analytic and algebraic criteria give exactly the same core.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open Filter Topology Set Equiv Sensor
open MvPolynomial
noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {F : E → Table I} {x : E}

theorem Chart.polynomial (h : Chart U F) (p : Polys I) :
    AnalyticOnNhd ℝ (fun y => eval (F y) p) U := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact analyticOnNhd_const
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p i ih =>
    simp only [map_mul,eval_X]
    exact ih.mul (h.entry i)

theorem Chart.identity_iff (h : Chart U F) (u : x ∈ U) (p : Polys I) :
    p ∈ identities ((𝓝 x).map F) ↔ ∀ y ∈ U, eval (F y) p = 0 := by
  rw [mem_id,eventually_map]
  constructor
  · intro m
    exact fun _ b => (h.polynomial p).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := 0)) h.connected u m b
  exact fun a => (h.region.eventually_mem u).mono a

theorem Chart.local_global (h : Chart U F) (u : x ∈ U) :
    identities ((𝓝 x).map F) = identities (𝓟 (F '' U)) := by
  ext p
  rw [h.identity_iff u p,mem_id,eventually_principal]
  simp only [forall_mem_image]

theorem Chart.prime (h : Chart U F) (u : x ∈ U) :
    (identities ((𝓝 x).map F)).IsPrime := by
  constructor
  · intro bad
    have a : (1 : Polys I) ∈ identities ((𝓝 x).map F) := by rw [bad]; exact Submodule.mem_top
    have e := (h.identity_iff u 1).mp a x u
    simp at e
  intro p q m
  by_cases a : p ∈ identities ((𝓝 x).map F)
  · exact .inl a
  rw [h.identity_iff u p] at a
  push Not at a
  obtain ⟨y,v,d⟩ := a
  right
  rw [h.local_global u,← h.local_global v,mem_id,eventually_map]
  filter_upwards [h.region.mem_nhds v,((h.polynomial p) y v).continuousAt.eventually_ne d]
    with t tU ne
  have prod := (h.identity_iff u _).mp m t tU
  rw [map_mul] at prod
  exact (mul_eq_zero.mp prod).resolve_left ne

theorem Chart.unique_core [Finite I] (h : Chart U F) (u : x ∈ U) :
    let J := identities ((𝓝 x).map F)
    J.minimalPrimes = {J} ∧ forced J = core U F := by
  haveI := h.prime u
  refine ⟨Ideal.minimalPrimes_eq_subsingleton_self,?_⟩
  ext a
  rw [forced_id,eventually_map]
  exact ⟨fun localFix => h.rigid u localFix,
    fun fixed => (h.region.eventually_mem u).mono fixed⟩

assert_kernel_only Chart.polynomial
assert_kernel_only Chart.identity_iff
assert_kernel_only Chart.local_global
assert_kernel_only Chart.prime
assert_kernel_only Chart.unique_core

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic

