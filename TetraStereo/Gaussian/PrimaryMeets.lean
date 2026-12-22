import TetraStereo.Gaussian.PrimaryDensities
import TetraStereo.Gaussian.ScalarMeets

/-!
# Graviterra — unequal finite ranks still determine the same order of meets

Two different arithmetic spaces interpret the same unary tests. The
rank gaps of finite conjunctions are integrals of common bounded profiles
against two densities. Absolute continuity in one direction transfers
inclusion of arbitrary meets. Only continuity from above in the separate
spaces is used. In particular the tests need not form a countable family.
-/

noncomputable section
namespace Graviterra.Primary

open MeasureTheory Filter Topology Set ScalarMeets Cardinal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V W A : Type} [AddCommGroup V] [AddCommGroup W] {κ : Cardinal.{0}}

structure Tests (S : Space V κ) (A : Type) where
  holds : A → Set V
  unary : ∀ a, S.G.unary (holds a)

namespace Tests
variable {S : Space V κ} {T : Space W κ} (P : Tests S A) (Q : Tests T A)

def finite (s : Finset A) : Set V := {x | ∀ a ∈ s, x ∈ P.holds a}
def meet (s : Set A) : Set V := {x | ∀ a ∈ s, x ∈ P.holds a}

theorem meet_unary (s : Set A) : S.G.unary (P.meet s) := by
  have h := all_unary S (fun a : s => P.holds a) (fun a => P.unary a)
  simpa only [meet, Subtype.forall] using h

theorem finite_unary (s : Finset A) : S.G.unary (P.finite s) :=
  P.meet_unary (s : Set A)

theorem meet_union (s t : Set A) : P.meet (s ∪ t) = P.meet s ∩ P.meet t := by
  ext
  simp only [meet, mem_setOf_eq, mem_inter_iff, mem_union]
  grind

theorem meet_sUnion (s : Set (Set A)) (v : V) :
    v ∈ P.meet (⋃₀ s) ↔ ∀ t ∈ s, v ∈ P.meet t := by
  simp only [meet, mem_setOf_eq, mem_sUnion]
  grind

theorem meet_singleton (a : A) : P.meet {a} = P.holds a := by
  ext
  simp [meet]

theorem compact : ScalarFibres.CosetCompact P.meet := by
  intro I _ F hne hd hdir
  apply S.compact F hne _ hdir
  intro i
  obtain ⟨s, hs⟩ := hd i
  exact ⟨⟨P.meet s, P.meet_unary s⟩,hs⟩

open Classical in
def window (s : Set A) (t : Finset A) := t.filter (· ∈ s)

theorem window_mem {s : Set A} {t : Finset A} {a : A} :
    a ∈ window s t ↔ a ∈ t ∧ a ∈ s := by simp [window]

theorem converge (s : Set A) :
    Tendsto (fun t => S.G.r (P.finite (window s t))) atTop (𝓝 (S.G.r (P.meet s))) := by
  apply tendsto_atTop_isGLB
  · intro t u h
    apply ScalarMeets.mono S (P.finite_unary _) (P.finite_unary _)
    intro x hx a ha
    obtain ⟨ht,hs⟩ := window_mem.mp ha
    exact hx a (window_mem.mpr ⟨h ht,hs⟩)
  constructor
  · rintro _ ⟨t,rfl⟩
    exact ScalarMeets.mono S (P.meet_unary _) (P.finite_unary _)
      (fun _ hx a ha => hx a (window_mem.mp ha).2)
  intro b hb
  let R := fun a : A => {x | a ∈ s → x ∈ P.holds a}
  have u (a : A) : S.G.unary (R a) := by
    by_cases h : a ∈ s
    · simpa [R,h] using P.unary a
    simpa [R,h,meet] using P.meet_unary ∅
  apply S.infBound R u
  intro t
  have e : {x | ∀ i ∈ t, x ∈ R i} = P.finite (window s t) := by
    ext
    simp only [R,finite,mem_setOf_eq,window_mem]
    grind
  rw [e]
  exact hb ⟨t,rfl⟩

/-- Gaps are tested only on two finite conjunctions. The parameter M may
absorb different rank normalizations by rescaling the two densities. -/
def Weighted (u v : Density μ) (M : ℝ) : Prop :=
  ∀ p q : Finset A, p ⊆ q →
    ∃ d : X → ℝ, Measurable d ∧ (∀ x, 0 ≤ d x ∧ d x ≤ M) ∧
      S.G.r (P.finite p) - S.G.r (P.finite q) = (∫ x, u.val x * d x ∂μ) ∧
      T.G.r (Q.finite p) - T.G.r (Q.finite q) = (∫ x, v.val x * d x ∂μ)

variable {P Q} {u v : Density μ} {M : ℝ}

theorem Weighted.symm (H : P.Weighted Q u v M) : Q.Weighted P v u M := by
  intro p q h
  obtain ⟨d,hd,hb,hu,hv⟩ := H p q h
  exact ⟨d,hd,hb,hv,hu⟩

theorem Weighted.transfer (H : P.Weighted Q u v M) (h : u.Dominates v)
    {s t : Set A} (le : P.meet s ⊆ P.meet t) : Q.meet s ⊆ Q.meet t := by
  have a := (P.converge s).sub (P.converge (s ∪ t))
  rw [P.meet_union, inter_eq_self_of_subset_left le, sub_self] at a
  have b := (Q.converge s).sub (Q.converge (s ∪ t))
  by_contra ne
  have r : T.G.r (Q.meet (s ∪ t)) < T.G.r (Q.meet s) := by
    rw [Q.meet_union]
    apply T.G.strict (T.G.meet (Q.meet_unary s) (Q.meet_unary t)) (Q.meet_unary s)
      inter_subset_left
    exact fun e => ne (fun x hx => (show x ∈ Q.meet s ∩ Q.meet t from e.symm ▸ hx).2)
  obtain ⟨ε, hp, hl⟩ := exists_between (sub_pos.mpr r)
  obtain ⟨δ,hd,modulus⟩ := u.modulus v h M hp
  obtain ⟨w,hw,hw'⟩ := ((a.eventually (gt_mem_nhds hd)).and
    (b.eventually (lt_mem_nhds hl))).exists
  have sub : window s w ⊆ window (s ∪ t) w := by
    intro i hi
    obtain ⟨hi,hs⟩ := window_mem.mp hi
    exact window_mem.mpr ⟨hi,Or.inl hs⟩
  obtain ⟨d,hm,hb,hu,hv⟩ := H _ _ sub
  exact hw'.not_ge ((hv.trans_lt (modulus d hm hb (hu.symm.trans_lt hw))).le)

theorem Weighted.order (H : P.Weighted Q u v M)
    (h : ∀ᵐ x ∂μ, 0 < u.val x ↔ 0 < v.val x) (s t : Set A) :
    P.meet s ⊆ P.meet t ↔ Q.meet s ⊆ Q.meet t := by
  have h0 := (u.positivity_iff v).mp h
  exact ⟨H.transfer ((u.dominates_iff v).mpr fun s hs => (h0 s hs).mp),
    H.symm.transfer ((v.dominates_iff u).mpr fun s hs => (h0 s hs).mpr)⟩

end Tests
end Graviterra.Primary

#print axioms Graviterra.Primary.Tests.converge
#print axioms Graviterra.Primary.Tests.Weighted.transfer
#print axioms Graviterra.Primary.Tests.Weighted.order
