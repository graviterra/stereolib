import TetraStereo.Combinatorics.UniversalMolClarFour38

/-! # The 38-site disk retains its sharp Clar bound with one axis -/
namespace TetraStereo.Clar.Patch38
open Matching Columns Finset MvPolynomial
open scoped Classical
noncomputable section

theorem sizes (x : Bits Idx) (f : Form) (u : Based (pt x) f) (m : BondSpace G.edge f) :
    ∃ n ≤ 5, ∃ S : Finset Form, S.card = 2^n ∧ ZList G.edge x f S := by
  rcases classify u m with good|⟨g,v⟩
  · obtain ⟨a⟩ := m.expansion
    obtain ⟨n,d⟩ := split_exists u
    obtain ⟨pk,S,k,spec,in_span⟩ := exact_fiber chart a (Columns.thin m) d
    refine ⟨n,upper _ pk,S,k,fun p => ⟨fun hp => ?_,?_⟩⟩
    · obtain ⟨b,t,e⟩ := (spec _).mp hp
      exact ⟨b,(in_span p hp).some.bond t,e.corners⟩
    rintro ⟨b,h,e⟩
    exact (spec _).mpr ⟨b,Columns.thin h,good _ b h e⟩
  exact ⟨2,by decide,quartet f g,v.size,v.one⟩

theorem bound : ZBound G.edge 5 := by
  intro x f u m
  obtain ⟨n,le,S,sz,e⟩ := sizes x f u m
  exact ⟨S,sz.le.trans (Nat.pow_le_pow_right (by decide) le),e⟩

theorem one_axis : CornerSharp G.edge 5 := bound.sharp capacity

theorem finite : Ear.FiniteFibers G.edge := bound.finite

theorem no_circle : ¬ Ear.CircleFamily G.edge := fun h => (Ear.circle_iff.mp h) finite

theorem intermediate : Ear.FiniteFibers G.edge ∧ ¬ Ear.Coincide G.edge := ⟨finite,separated⟩

assert_kernel_only sizes
assert_kernel_only one_axis
assert_kernel_only intermediate
end
end TetraStereo.Clar.Patch38
