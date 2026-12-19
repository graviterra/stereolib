import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingNetworkPalette

/-!
# A single marked site detects the obstruction to universal recovery

A subgroup of invisible exchanges need not itself be the stabilizer of any
marking. Colour one of its nontrivial orbits, then single out one site in
that orbit. All bonds keep the same label. Each symmetry lost on refining
the marking differs from a surviving one by an invisible exchange.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Universal.Choice.Orbit Equiv Recover Flex

variable {I : Type} {bond : I → I → Prop} {p : I → V} {N : Subgroup (Perm I)}

/-- Any nontrivial subgroup of geometric candidates yields a strictly
nested pair of marked stabilizers with identical images modulo left
multiplication by the subgroup. Normality is unnecessary. -/
theorem single_site_refinement (le : N ≤ candidates bond p) {n : Perm I}
    (hn : n ∈ N) (ne : n ≠ 1) :
    ∃ (m m' : Marking I) (i : I), m.bond = m'.bond ∧
      (∀ x y, m.bond x y ≤ 1) ∧ (∀ x, m.kind x = 1 ∨ m.kind x = 2) ∧
      m'.kind i = 0 ∧ (∀ x, x ≠ i → m'.kind x = m.kind x) ∧
      Marks bond m ∧ Marks bond m' ∧
      stabilizer m (table p) ≠ stabilizer m' (table p) ∧
      (∀ a ∈ stabilizer m (table p), ∃ b ∈ stabilizer m' (table p), a * b⁻¹ ∈ N) ∧
      stabilizer m' (table p) ≤ stabilizer m (table p) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ i := by
    by_contra! h
    exact ne (Equiv.ext h)
  let O (x : I) := ∃ k ∈ N, k i = x
  have oi : O i := ⟨1,N.one_mem,rfl⟩
  have maps (k : Perm I) (hk : k ∈ N) (x : I) : O x → O (k x) := by
    rintro ⟨g,hg,rfl⟩
    exact ⟨k * g,N.mul_mem hk hg,rfl⟩
  have invariant (k : Perm I) (hk : k ∈ N) (x : I) : O (k x) ↔ O x :=
    ⟨fun hx => by simpa using maps _ (N.inv_mem hk) _ hx,maps _ hk _⟩
  let m : Marking I := ⟨fun x => if O x then 1 else 2,fun x y => if bond x y then 1 else 0⟩
  let m' : Marking I := ⟨fun x => if x = i then 0 else m.kind x,m.bond⟩
  have colours (x : I) : m.kind x = 1 ∨ m.kind x = 2 := by
    by_cases h : O x <;> simp [m,h]
  have nz (x : I) : m.kind x ≠ 0 := by
    rcases colours x with h|h <;> simp [h]
  have support : Marks bond m := by
    intro x y
    by_cases h : bond x y <;> simp [m,h]
  have sub : N ≤ stabilizer m (table p) := by
    intro k hk
    refine ⟨⟨fun x => ?_,fun x y => ?_⟩,(le hk).2⟩
    · simp only [m,invariant k hk x]
    simp only [m,(le hk).1 x y]
  have pin (a : Perm I) :
      a ∈ stabilizer m' (table p) ↔ a ∈ stabilizer m (table p) ∧ a i = i := by
    constructor
    · intro ha
      have fixed : a i = i := by
        by_contra h
        have eq := ha.1.1 i
        simp [m',h,nz] at eq
      refine ⟨⟨⟨fun x => ?_,ha.1.2⟩,ha.2⟩,fixed⟩
      by_cases hx : x = i
      · rw [hx,fixed]
      have ax : a x ≠ i := fun h => hx (a.injective (h.trans fixed.symm))
      simpa [m',hx,ax] using ha.1.1 x
    rintro ⟨ha,fixed⟩
    refine ⟨⟨fun x => ?_,ha.1.2⟩,ha.2⟩
    have ax : a x = i ↔ x = i := by rw [← fixed, a.injective.eq_iff,fixed]
    simp only [m',ax,ha.1.1 x]
  refine ⟨m,m',i,rfl,?_,colours,by simp [m'],fun x hx => by simp [m',hx],
    support,support,?_,?_,fun a ha => ((pin a).mp ha).1⟩
  · intro x y
    by_cases h : bond x y <;> simp [m,h]
  · intro e
    have h := sub hn
    rw [e] at h
    exact hi ((pin n).mp h).2
  intro a ha
  have ai : O (a i) := by
    by_contra h
    have eq := ha.1.1 i
    simp [m,h,oi] at eq
  obtain ⟨k,hk,ki⟩ := ai
  refine ⟨k⁻¹ * a,(pin _).mpr ⟨(stabilizer m _).mul_mem (sub (N.inv_mem hk)) ha,?_⟩,?_⟩
  · rw [Perm.mul_apply,← ki]
    exact k.symm_apply_apply i
  rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
  exact hk

/-- The two possible stabilizers agree up to left multiplication by N. -/
theorem orbit_refinement (le : N ≤ candidates bond p) {n : Perm I}
    (hn : n ∈ N) (ne : n ≠ 1) :
    ∃ m m' : Marking I, Marks bond m ∧ Marks bond m' ∧
      stabilizer m (table p) ≠ stabilizer m' (table p) ∧
      (∀ a ∈ stabilizer m (table p), ∃ b ∈ stabilizer m' (table p), a * b⁻¹ ∈ N) ∧
      stabilizer m' (table p) ≤ stabilizer m (table p) := by
  obtain ⟨m,m',_,_,_,_,_,_,hm,hm',ne',cover,sub⟩ := single_site_refinement le hn ne
  exact ⟨m,m',hm,hm',ne',cover,sub⟩

assert_kernel_only single_site_refinement
assert_kernel_only orbit_refinement

end TetraStereo.Combinatorics.RingBoundary.Network
