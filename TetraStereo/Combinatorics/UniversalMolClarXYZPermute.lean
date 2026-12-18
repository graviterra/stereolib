import TetraStereo.Combinatorics.UniversalMolClarXYZHomogeneous

/-! # A lower flip uniformly permutes the equal-spectator outcomes -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {t : I}

theorem Top.lower (k : Top c S v u a b) (g : Covered c S) (h : Below c S v a t)
    (both : Both S v b) :
    ∃ e : Equiv.Perm (Bits I), (∀ z, alike a u z ↔ alike a u (e z)) ∧
      ∀ z, ∃ q ≠ 0, Oppose c S v b (e z) z q := by
  obtain ⟨⟨f,r⟩,bs⟩ := h.active k.toRim g both
  have copy (y z : Bits I) (q : ℂ) (p : Oppose c S t a y z q) : Oppose c S v b y z q :=
    fun s d hd l => p s d hd (h.single k.toRim g hd l)
  obtain ⟨w,l⟩|⟨j,l⟩ := r.alternative g
  · refine ⟨flipAt (.inl f),fun z => ?_,fun z => ?_⟩
    · change _ ↔ alike a u (turn z (.inl f))
      simp [alike,turn,Ne.symm r.ne]
    obtain ⟨q,nq,p⟩ := l.opposite r g z
    exact ⟨q,nq,copy _ _ _ p⟩
  obtain ⟨⟨i,x⟩,_⟩ := l.active r g bs
  have ne : u ≠ j := by
    intro eq
    have d := k.west.symm.trans ((congrArg _ eq).trans l.pos)
    rw [h.pos] at d
    simp [Hex.west,north,south] at d
  refine ⟨flipBoth j f,fun z => ?_,fun z => ?_⟩
  · change _ ↔ alike a u (toggle z j f)
    simp [alike,toggle,turn,Ne.symm r.ne,ne]
  obtain ⟨q,nq,p⟩ := l.opposite r g x z
  exact ⟨q,nq,copy _ _ _ p⟩

theorem Top.equal_cost (k : Top c S v u a b) (g : Covered c S) (h : Below c S v a t)
    (A : Pair E → ℂ) :
    part (alike a u) (bothSub c S A v b) = part (alike a u) (bothSum c S A v b) := by
  by_cases m : Both S v b
  · obtain ⟨e,n,o⟩ := k.lower g h m
    exact part_change e n fun z => by
      obtain ⟨q,l,p⟩ := o z
      exact (p.difference l A).symm
  unfold Both at m
  push Not at m
  obtain ⟨s,n⟩ := m
  have empty (z) : single c S A v b s z = 0 :=
    sum_eq_zero fun d hd => (n d (mem_filter.mp hd).1 (mem_filter.mp hd).2).elim
  apply sum_congr rfl
  intro z _
  cases s <;> simp [bothSub,bothSum,empty]

assert_kernel_only Top.lower
assert_kernel_only Top.equal_cost
end
end TetraStereo.Clar.XYZ
