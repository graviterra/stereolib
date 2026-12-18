import TetraStereo.Combinatorics.UniversalMolClarStationary

/-! # Rigidity of the active union at maximum fiber size

Every nonreal prime supplies a moving vertex, whose active component
stays in that prime. An additional moving component would increase the
packing. Conversely, the presence of a full number of disjoint nonreal
product blocks certifies equality even without planarity.
-/
namespace TetraStereo.Clar.Expansion
open Finset Equiv MvPolynomial Relation
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {f : Poly (Sites I)}
  {x : Bits I} {P : Perm I} {n : ℕ} {U : Fin n → Finset (Sites I)}

theorem components (a : Expansion E f) (z y : Sites I) :
    a.component z = a.component y ∨ Disjoint (a.component z) (a.component y) := by
  by_cases h : y ∈ a.component z
  · have e : z ∈ a.component y := mem_filter.mpr ⟨mem_univ _,.symm _ _ (mem_filter.mp h).2⟩
    exact .inl (Subset.antisymm (a.component_sub (a.component_closed _) e)
      (a.component_sub (a.component_closed _) h))
  refine .inr (disjoint_left.mpr fun u hu hv => ?_)
  exact h (mem_filter.mpr ⟨mem_univ _,.trans _ _ _ (mem_filter.mp hu).2
    (.symm _ _ (mem_filter.mp hv).2)⟩)

theorem saturate (a : Expansion E f) (hp : P ∈ a.s)
    (maximal : ∀ m, Pack E m → m ≤ n)
    (d : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (s : Fin n → I) (mem : ∀ i, Sum.inr (s i) ∈ U i)
    (mobile : ∀ i, a.Mobile P (s i)) (closed : ∀ i, ∀ Q ∈ a.s, internal Q (U i)) :
    ∀ r, a.Mobile P r → ∃ i, a.component (.inr r) = a.component (.inr (s i)) := by
  intro r active
  by_contra! bad
  let C (i : Fin n) := a.component (.inr (s i))
  have sub (i) : C i ⊆ U i := a.component_sub (closed i) (mem i)
  have away (i) : Disjoint (a.component (.inr r)) (C i) :=
    (a.components _ _).resolve_left (bad i)
  have can (j : I) (h : a.Mobile P j) :
      internal P (a.component (.inr j)) ∧
      ∃ Q, Allowed E Q ∧ internal Q (a.component (.inr j)) ∧
        ∃ v, Sum.inr v ∈ a.component (.inr j) ∧ Q v ≠ P v := by
    obtain ⟨Q,hQ,e⟩ := h
    exact ⟨a.component_closed _ _ hp,Q,a.ok Q hQ,a.component_closed _ _ hQ,j,
      a.in_component _,e⟩
  apply Nat.not_succ_le_self n
  apply maximal
  refine ⟨P,Fin.cons (a.component (.inr r)) C,a.ok _ hp,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj]
    · exact fun h => (h trivial).elim
    · exact fun _ => away _
    · exact fun _ => (away _).symm
    · exact fun ne => (d _ _ ne).mono (sub _) (sub _)
  · intro i
    cases i using Fin.cases with
    | zero => exact can _ active
    | succ j => exact can _ (mobile j)

/-- Each block is exactly one active component, and uses all of it as
a nonreal prime factor. Every remaining component is a single dimer. -/
structure Extremal (a : Expansion E f) (x : Bits I) (P : Perm I)
    (U : Fin n → Finset (Sites I)) : Prop where
  reference : P ∈ a.s
  disjoint : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  closed : ∀ i, ∀ Q ∈ a.s, internal Q (U i)
  full : ∀ i, ∃ r, Sum.inr r ∈ U i ∧ a.Mobile P r
  complex : ∀ i, NonrealBlock x (U i) f
  prime : ∀ i, Prime (slice x (U i) f)
  vars : ∀ i, (slice x (U i) f).vars = U i
  exact_block : ∀ i r, Sum.inr r ∈ U i → a.component (.inr r) = U i
  moves : ∀ r, a.Mobile P r ↔ ∃ i, Sum.inr r ∈ U i

theorem extremal (c : Chart E) (a : Expansion E f) (t : Thin f)
    (b : Based (pt x) f) (maximal : ∀ m, Pack E m → m ≤ n) :
    Split (pt x) f n ↔ ∃ P U, Extremal (n := n) a x P U := by
  constructor
  · intro h
    obtain ⟨P,hP,_⟩ := a.compatible x (by rw [show eval (pt x) f = 1 from b];exact one_ne_zero)
    obtain ⟨p,hp,d⟩ := h.primes t
    let U (i : Fin n) := (p i).vars
    have parts (i) := slice_divisor t b (hp i).1.1 (hp i).1.2.2
    have closed (i) := (parts i).1.closed c a
    have changes (i) (r) (h : Sum.inr r ∈ U i) : a.Mobile P r := by
      by_contra k
      exact disjoint_left.mp ((static_iff.mp k).avoid t b (hp i).1 (hp i).2)
        (by simp [pairSites]) h
    have nonempty (i) : ∃ r, Sum.inr r ∈ U i := by
      obtain ⟨l|r,mem⟩ := (hp i).1.uses t b
      · exact ⟨P.symm l,(closed i P hP _).mp (by rwa [P.apply_symm_apply])⟩
      · exact ⟨r,mem⟩
    choose s mem using nonempty
    have live (i) := changes i (s i) (mem i)
    have sat := a.saturate (U := U) hP maximal d s mem live closed
    have sub (i) := a.component_sub (closed i) (mem i)
    have covers (i) (r) (m : Sum.inr r ∈ U i) :
        a.component (.inr r) = a.component (.inr (s i)) := by
      obtain ⟨j,hj⟩ := sat r (changes i r m)
      have e : i = j := by
        by_contra ne
        exact disjoint_left.mp (d i j ne) m (sub j (hj ▸ a.in_component (.inr r)))
      rwa [e]
    have eq (i) : a.component (.inr (s i)) = U i := by
      apply Subset.antisymm (sub i)
      have incl (r) (m : Sum.inr r ∈ U i) : Sum.inr r ∈ a.component (.inr (s i)) := by
        rw [←covers i r m];exact a.in_component _
      rintro (l|r) hl
      · obtain ⟨r,rfl⟩ := P.surjective l
        exact (a.component_closed _ _ hP r).mpr (incl _ ((closed i P hP r).mp hl))
      · exact incl _ hl
    refine ⟨P,U,hP,d,closed,fun i => ⟨s i,mem i,live i⟩,?_,?_,?_,
      fun i r m => (covers i r m).trans (eq i),?_⟩
    · exact fun i => ⟨(parts i).1,by unfold U;rw [(parts i).2];exact (hp i).1.2.1⟩
    · intro i;unfold U;rw [(parts i).2];exact (hp i).2
    · intro i;unfold U;rw [(parts i).2]
    intro r
    constructor
    · intro hr
      obtain ⟨i,hi⟩ := sat r hr
      exact ⟨i,by rw [←eq i,←hi];exact a.in_component _⟩
    · rintro ⟨i,hi⟩;exact changes i r hi
  · rintro ⟨P,U,h⟩
    obtain ⟨m,r⟩ := split_exists b
    rwa [le_antisymm (r.bound_blocks t ⟨U,h.disjoint,h.complex⟩)
      (maximal m (a.packing c t r))]

assert_kernel_only extremal
end
end TetraStereo.Clar.Expansion
