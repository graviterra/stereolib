import TetraStereo.Combinatorics.UniversalMolClarMinor
import TetraStereo.Combinatorics.UniversalMolClarLaw

/-! # Exact one-axis ambiguity on the 28-site patch

The rank certificate applies to the entire drawing span. The
upper bound allows arbitrary pure competitors in that span.
The lower bound is attained simultaneously by orthogonal rays.
-/
namespace TetraStereo.Clar
open Finset MvPolynomial Columns
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {f g : Poly (Sites I)} {n : ℕ}

theorem Expansion.bond (a : Expansion E f) (tf : Thin f) : BondSpace E f := by
  have g : BondSpace E (∑ P ∈ a.s, C (a.a P) * dimer P) :=
    .sum _ _ fun P hp => .scale _ (.atom ⟨P,a.ok _ hp,rfl⟩)
  have e : f = ∑ P ∈ a.s, C (a.a P) * dimer P := by
    apply corners_ext tf (Columns.thin g)
    intro z
    rw [a.value,map_sum]
    apply sum_congr rfl
    intro P _
    simp [eval_dimer]
  rwa [e]

def SameCorners (f g : Poly (Sites I)) := ∀ z, prob f [] (pt z) = prob g [] (pt z)

def CornerSharp (E : I → I → Prop) (n : ℕ) :=
  (∀ f, BondSpace E f → f ≠ 0 →
    ∃ S : Finset (Poly (Sites I)), S.card ≤ 2^n ∧ Distinct S ∧
      (∀ p ∈ S, BondSpace E p ∧ p ≠ 0 ∧ SameCorners p f) ∧
      ∀ q, BondSpace E q → q ≠ 0 → SameCorners q f → ∃ p ∈ S, ∃ u : ℂ, u ≠ 0 ∧ q = C u * p) ∧
  ∃ S : Finset (Poly (Sites I)), S.card = 2^n ∧
    (∀ p ∈ S, BondSpace E p ∧ p ≠ 0) ∧
    ∀ p ∈ S, ∀ q ∈ S, SameCorners p q ∧ (p ≠ q → traceZ (p * bar q) = 0)

theorem corner_sharp (rank : Independent E) (s : Sharp E n) : CornerSharp E n := by
  constructor
  · intro f hf nf
    obtain ⟨a⟩ := hf.expansion
    obtain ⟨T,b,d,t,g⟩ := s.1.1 f a (Columns.thin hf) nf
    let S := T.filter (BondSpace E)
    refine ⟨S,(card_filter_le _ _).trans b,
      fun _ hp _ hq => d _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1,?_,?_⟩
    · intro p hp
      obtain ⟨ht,m⟩ := mem_filter.mp hp
      exact ⟨m,(t _ ht).2.1,(pure_iff rank m hf).mp (t _ ht).2.2⟩
    · intro q hq nq eq
      obtain ⟨p,hp,u,nu,e⟩ := g q (Columns.thin hq) nq ((pure_iff rank hq hf).mpr eq)
      have m : BondSpace E p := by
        have h : BondSpace E (C u⁻¹ * q) := .scale _ hq
        rw [e,← mul_assoc,← map_mul,inv_mul_cancel₀ nu,map_one,one_mul] at h
        exact h
      exact ⟨p,mem_filter.mpr ⟨hp,m⟩,u,nu,e⟩
  · obtain ⟨S,k,h,e⟩ := s.2
    have m (p) (hp : p ∈ S) := (h p hp).2.2.some.bond (h p hp).1
    exact ⟨S,k,fun p hp => ⟨m p hp,(h p hp).2.1⟩,fun p hp q hq =>
      ⟨(pure_iff rank (m p hp) (m q hq)).mp (e p hp q hq).1,(e p hp q hq).2⟩⟩

theorem Patch28.one_axis : CornerSharp Patch28.G.edge 4 :=
  corner_sharp Patch28.full_rank benzo.2

theorem Patch28.coincide {f g : Poly (Sites Patch28.Idx)}
    (hf : BondSpace Patch28.G.edge f) (hg : BondSpace Patch28.G.edge g) :
    SameCorners f g ↔ BornEq f g := (pure_iff Patch28.full_rank hf hg).symm

assert_kernel_only corner_sharp
assert_kernel_only Patch28.one_axis
assert_kernel_only Patch28.coincide
end
end TetraStereo.Clar
