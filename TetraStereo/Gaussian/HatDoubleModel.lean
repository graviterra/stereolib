import TetraStereo.Gaussian.HatDoubleGeometry

/-!
# Graviterra — lifting one model to two copies of a second interpretation

The coset condition separates over components. Every named linear equation
therefore has a doubled interpretation in the same language, and the
general lifting theorem applies with two different underlying spaces.
-/

noncomputable section
namespace Graviterra.Hat.Double

open Function Set Cardinal ScalarWitness ScalarFibres ScalarExchange
open scoped Cardinal

variable {V U : Type} [AddCommGroup V] {κ : Cardinal.{0}} {D : Language}

theorem compact_square {sub : U → Set V} (h : CosetCompact sub) :
    CosetCompact (fun L => square (sub L)) := by
  intro A ne F hn hc hd
  choose L hl using hc
  have h₁ (i) (a : V × V) (ha : a ∈ F i) (b : V) :
      b ∈ Prod.fst '' F i ↔ b - a.1 ∈ sub (L i) := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((hl i a ha v).mp hv).1
    intro hb
    exact ⟨(b,a.2),(hl i a ha _).mpr ⟨hb,((hl i a ha a).mp ha).2⟩,rfl⟩
  have h₂ (i) (a : V × V) (ha : a ∈ F i) (b : V) :
      b ∈ Prod.snd '' F i ↔ b - a.2 ∈ sub (L i) := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((hl i a ha v).mp hv).2
    intro hb
    exact ⟨(a.1,b),(hl i a ha _).mpr ⟨((hl i a ha a).mp ha).1,hb⟩,rfl⟩
  have directed (f : V × V → V) (i j : A) :
      ∃ k, f '' F k ⊆ (f '' F i) ∩ (f '' F j) := by
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,(hk hv).1,rfl⟩,⟨v,(hk hv).2,rfl⟩⟩
  obtain ⟨x,hx⟩ := h (fun i => Prod.fst '' F i) (fun i => (hn i).image _)
    (fun i => ⟨L i,by rintro _ ⟨v,hv,rfl⟩; exact h₁ i v hv⟩) (directed _)
  obtain ⟨y,hy⟩ := h (fun i => Prod.snd '' F i) (fun i => (hn i).image _)
    (fun i => ⟨L i,by rintro _ ⟨v,hv,rfl⟩; exact h₂ i v hv⟩) (directed _)
  refine ⟨(x,y),?_⟩
  intro i
  obtain ⟨v,hv⟩ := hn i
  exact (hl i v hv _).mpr ⟨(h₁ i v hv x).mp (hx i),(h₂ i v hv y).mp (hy i)⟩

def model (M : Model D V κ) : Model D (V × V) κ where
  G := geometry M.G
  sub L := square (M.sub L)
  ev P := both (M.ev P)
  ordered L K := (M.ordered L K).trans (square_mono _ _).symm
  meets A v := by
    change v.1 ∈ M.sub (D.infs A) ∧ v.2 ∈ M.sub (D.infs A) ↔ _
    rw [M.meets,M.meets]
    exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩
  unary L := ⟨_,M.unary L,rfl⟩
  label P := ⟨_,M.label P,rfl⟩
  zero P := ⟨M.zero P,M.zero P⟩
  add P _ _ hx hy := ⟨M.add P hx.1 hy.1,M.add P hx.2 hy.2⟩
  diff P _ _ hx hy := ⟨M.diff P hx.1 hy.1,M.diff P hx.2 hy.2⟩
  direction P := (congrArg square (M.direction P)).trans (both_vert _)
  full := by intro I _; rw [M.full,both_full]
  both P Q := (congrArg both (M.both P Q)).trans (both_inter _ _)
  pull f P u := and_congr (M.pull f P (Prod.fst ∘ u)) (M.pull f P (Prod.snd ∘ u))
  drop P u := by
    change Prod.fst ∘ u ∈ M.ev (D.drop P) ∧ Prod.snd ∘ u ∈ M.ev (D.drop P) ↔ _
    rw [M.drop,M.drop]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      refine ⟨(x,y),?_⟩
      change Prod.fst ∘ plug u (x,y) ∈ M.ev P ∧ Prod.snd ∘ plug u (x,y) ∈ M.ev P
      rw [plug_apply,plug_apply]
      exact ⟨hx,hy⟩
    rintro ⟨v,hv⟩
    change Prod.fst ∘ plug u v ∈ M.ev P ∧ Prod.snd ∘ plug u v ∈ M.ev P at hv
    rw [plug_apply,plug_apply] at hv
    exact ⟨⟨_,hv.1⟩,⟨_,hv.2⟩⟩
  compact := compact_square M.compact

variable {K : Type} [Field K] [Module K V] {M N : Model D V κ}

theorem linear (L : ScalarLift.LinearLanguage M N K) :
    ScalarLift.LinearLanguage M (model N) K where
  scalar k := by
    obtain ⟨P,hp,hq⟩ := L.scalar k
    refine ⟨P,hp,?_⟩
    intro u
    rw [Prod.ext_iff]
    exact and_congr (hq (Prod.fst ∘ u)) (hq (Prod.snd ∘ u))
  sum := by
    obtain ⟨P,hp,hq⟩ := L.sum
    refine ⟨P,hp,?_⟩
    intro u
    rw [Prod.ext_iff]
    exact and_congr (hq (Prod.fst ∘ u)) (hq (Prod.snd ∘ u))

theorem lift (L : ScalarLift.LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (size : #(V ⊕ (V × V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] V × V, ∀ {I : Type} [Fintype I] (P : D.Pred I) (u : I → V),
      u ∈ M.ev P ↔ onBoth (N.ev P) (g ∘ u) := by
  obtain ⟨g,hg,_⟩ := ScalarLift.lift _ _ K (linear L) hκ size
    (fun _ : Empty => id) (fun _ => id) (fun i => i.elim)
  exact ⟨g,hg⟩

#print axioms compact_square
#print axioms model
#print axioms linear
#print axioms lift

end Graviterra.Hat.Double
