import TetraStereo.Combinatorics.UniversalPackingOrder
import TetraStereo.Combinatorics.UniversalHingeRational

/-!
# Correcting the lengths of a perturbed drawing

A finite sweep composes local corrections. Each write leaves every
already repaired constraint invariant. Rational trial coordinates
suffice for every open joint predicate at a regular drawing.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

def Corrects (f : Step I → (I → V) → V) : Prop :=
  ∀ r p, r.pins.Fits p (p r.site) → r.pins.Regular p (p r.site) →
    f r p = p r.site ∧ ContinuousAt (f r) p ∧
    ∀ᶠ q in 𝓝 p, r.pins.Fits q (f r q)

variable [DecidableEq I] (f : Step I → (I → V) → V)

def sweep : List (Step I) → (I → V) → (I → V)
  | [], p => p
  | r::rs, p =>
    let q := sweep rs p
    Function.update q r.site (f r q)

theorem sweep_spec (hf : Corrects f) {rs : List (Step I)} {p : I → V}
    (ord : Ordered rs) (sol : Satisfies rs p) (reg : Regular rs p) :
    sweep f rs p = p ∧ ContinuousAt (sweep f rs) p ∧
    ∀ᶠ q in 𝓝 p, Satisfies rs (sweep f rs q) := by
  induction rs with
  | nil => exact ⟨rfl,continuousAt_id,Eventually.of_forall (by simp [Satisfies])⟩
  | cons r rs ih =>
    have o : Ordered rs := by
      rw [Ordered] at ord
      exact ord.2.2
    obtain ⟨eq,c,h⟩ := ih o (fun s hs => sol s (List.mem_cons_of_mem _ hs))
      (fun s hs => reg s (List.mem_cons_of_mem _ hs))
    obtain ⟨fixed,cf,g⟩ := hf r p (sol r List.mem_cons_self) (reg r List.mem_cons_self)
    have t : Tendsto (sweep f rs) (𝓝 p) (𝓝 p) := by simpa only [eq] using c.tendsto
    refine ⟨?_,?_,?_⟩
    · rw [sweep,eq,fixed,Function.update_eq_self]
    · have cc : ContinuousAt (fun q => f r (sweep f rs q)) p := by
        apply ContinuousAt.comp
        · rwa [eq]
        exact c
      exact c.update r.site cc
    filter_upwards [h,t.eventually g] with q a b
    exact Ordered.extend ord a b

theorem rational_trial (hf : Corrects f) {rs : List (Step I)} {p : I → V}
    (ord : Ordered rs) (sol : Satisfies rs p) (reg : Regular rs p)
    {U : Set (I → V)} (o : IsOpen U) (m : p ∈ U) :
    ∃ z : UniversalStereo.Coord I → ℚ,
      let q := sweep f rs (UniversalStereo.decode (fun i => (z i : ℝ)))
      Satisfies rs q ∧ q ∈ U := by
  obtain ⟨eq,c,h⟩ := sweep_spec f hf ord sol reg
  have g : ∀ᶠ q in 𝓝 p, sweep f rs q ∈ U :=
    c.eventually (o.mem_nhds (eq.symm ▸ m))
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp (h.and g)
  obtain ⟨z,hz⟩ := Hinge.rational_open op mem
  exact ⟨z,sub hz⟩

assert_kernel_only sweep_spec
assert_kernel_only rational_trial
end
end TetraStereo.Combinatorics.Universal.Packing
