import TetraStereo.Combinatorics.UniversalRingNetworkSensorAnalyticFixed

/-!
# Analytic observation and geometric symmetry on the same branch

An observation can vary analytically even when it is far from locally
constant. Test any property of the two symmetry sets. If the property
persists in one open window, it holds on a dense open part of the
branch and can be evaluated by comparing the two branch cores.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open Filter Topology Set Equiv
noncomputable section

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {F G : X → Table I} {K : Set (Perm I)}

/-- A generic observation symmetry and a generic geometric symmetry
can always be tested on the very same realization. -/
theorem Chart.joint (f : Chart U F) (g : Chart U G) (fin : K.Finite) :
    let locus := {x | x ∈ U ∧ K ∩ mask (F x) = K ∩ core U F ∧
      K ∩ mask (G x) = K ∩ core U G}
    IsOpen locus ∧ U ⊆ closure locus := by
  let A := {x | x ∈ U ∧ K ∩ mask (F x) = K ∩ core U F}
  let B := {x | x ∈ U ∧ K ∩ mask (G x) = K ∩ core U G}
  obtain ⟨a,d⟩ := f.generic fin
  obtain ⟨b,e⟩ := g.generic fin
  have eq : {x | x ∈ U ∧ K ∩ mask (F x) = K ∩ core U F ∧
      K ∩ mask (G x) = K ∩ core U G} = A ∩ B := by
    exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  dsimp only
  rw [eq]
  refine ⟨a.inter b,fun x u => mem_closure_iff.mpr ?_⟩
  intro W op w
  obtain ⟨y,r,s⟩ := mem_closure_iff.mp (d u) W op w
  obtain ⟨z,⟨v,l⟩,m⟩ := mem_closure_iff.mp (e s.1) (W ∩ A) (op.inter a) ⟨r,s⟩
  exact ⟨z,v,l,m⟩

def locusOf (U : Set X) (F G : X → Table I) (K : Set (Perm I))
    (P : Set (Perm I) → Set (Perm I) → Prop) :=
  {x | x ∈ U ∧ P (K ∩ mask (F x)) (K ∩ mask (G x))}

theorem Chart.property_iff (f : Chart U F) (g : Chart U G) (fin : K.Finite)
    (ne : U.Nonempty) (P : Set (Perm I) → Set (Perm I) → Prop) :
    ((interior (locusOf U F G K P)).Nonempty ↔ P (K ∩ core U F) (K ∩ core U G)) ∧
    (U ⊆ closure (interior (locusOf U F G K P)) ↔ P (K ∩ core U F) (K ∩ core U G)) := by
  obtain ⟨a,b⟩ := f.joint g fin
  have forward : (interior (locusOf U F G K P)).Nonempty → P (K ∩ core U F) (K ∩ core U G) := by
    rintro ⟨x,t⟩
    obtain ⟨y,v,_,u,w⟩ := mem_closure_iff.mp (b (interior_subset t).1) _ isOpen_interior t
    rw [← u,← w]
    exact (interior_subset v).2
  have reverse : P (K ∩ core U F) (K ∩ core U G) →
      U ⊆ closure (interior (locusOf U F G K P)) := by
    intro h
    refine b.trans (closure_mono (interior_maximal ?_ a))
    rintro x ⟨xU,u,v⟩
    exact ⟨xU,by rw [u,v]; exact h⟩
  have exists_of_dense : U ⊆ closure (interior (locusOf U F G K P)) →
      (interior (locusOf U F G K P)).Nonempty := by
    intro d
    obtain ⟨x,u⟩ := ne
    exact (mem_closure_iff_frequently.mp (d u)).exists
  exact ⟨⟨forward,exists_of_dense ∘ reverse⟩,⟨forward ∘ exists_of_dense,reverse⟩⟩

/-- Even if the nontrivial observed permutation was allowed to vary
with the parameter, one fixed permutation works on the *whole branch*.
In contrast, different geometric failures may use different witnesses. -/
theorem Chart.survival_iff (f : Chart U F) (g : Chart U G) (fin : K.Finite)
    (ne : U.Nonempty) :
    (interior {x | x ∈ U ∧ (∀ a ∈ K, a ≠ 1 → a ∉ mask (F x)) ∧
      ∃ b ∈ K, b ≠ 1 ∧ b ∈ mask (G x)}).Nonempty ↔
    (∀ a ∈ K, a ≠ 1 → ∃ y ∈ U, a ∉ mask (F y)) ∧
      ∃ b ∈ K, b ≠ 1 ∧ ∀ z ∈ U, b ∈ mask (G z) := by
  let P := fun A B : Set (Perm I) => (∀ a ∈ K, a ≠ 1 → a ∉ A) ∧
      ∃ b ∈ K, b ≠ 1 ∧ b ∈ B
  have h := (f.property_iff g fin ne P).1
  have lift (A B : Set (Perm I)) : P (K ∩ A) (K ∩ B) ↔ P A B := by
    constructor
    · rintro ⟨n,b,u,v,_,t⟩
      exact ⟨fun a k e d => n a k e ⟨k,d⟩,b,u,v,t⟩
    rintro ⟨n,b,u,v,t⟩
    exact ⟨fun a k e d => n a k e d.2,b,u,v,u,t⟩
  simp only [locusOf,lift] at h
  refine h.trans (and_congr_left' ?_)
  apply forall_congr'
  intro a
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  simp [core]

assert_kernel_only Chart.joint
assert_kernel_only Chart.property_iff
assert_kernel_only Chart.survival_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic

