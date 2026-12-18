import TetraStereo.Combinatorics.UniversalMolClarSixPureAggregate

/-! # Propagation along a short alternating path

If two matchings cover the two edges of a doubled drawing at
every vertex, their orientation at one vertex determines it
along an alternating component. A path certificate includes
only the intermediate right vertices.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching
open scoped Classical
noncomputable section

variable {I : Type*} {E : I → I → Prop} {a b c d : I → I}
  {p q u v : Drawing E} {i j : I}

theorem SamePair.reverse (h : SamePair a b c d) : SamePair b a c d := by
  intro k
  rcases h k with ⟨x,y⟩|⟨x,y⟩
  · exact .inr ⟨y,x⟩
  exact .inl ⟨y,x⟩

theorem SamePair.flip (h : SamePair a b c d) : SamePair a b d c :=
  fun k => (h k).symm

theorem SamePair.fixed (h : SamePair a b c d) (e : c i = d i) : a i = c i ∧ b i = c i := by
  rcases h i with ⟨x,y⟩|⟨x,y⟩ <;> exact ⟨by simp [x,e],by simp [y,e]⟩

variable [DecidableEq I]

def chain (a b : I → I) (i j : I) : List I → Bool
  | [] => a i == b j
  | k :: l => a i == b k && chain a b k j l

theorem forced {l : List I} (h : SamePair p.val q.val a b)
    (c : chain a b i j l = true) (start : p.val i = a i) : p.val j = a j := by
  have step {x y : I} (k : a x = b y) (w : p.val x = a x) : p.val y = a y := by
    rcases h y with e|e
    · exact e.1
    have xy := p.val.injective (w.trans (k.trans e.1.symm))
    rwa [←xy]
  induction l generalizing i with
  | nil => exact step (beq_iff_eq.mp c) start
  | cons k l ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at c
    exact ih c.2 (step c.1 start)

theorem endpoint {l : List I} (h : SamePair p.val q.val a b)
    (c : chain a b i j l = true) :
    ∃ t, (t = p ∨ t = q) ∧ t.val i = a i ∧ t.val j = a j := by
  rcases h i with e|e
  · exact ⟨p,.inl rfl,e.1,forced h c e.1⟩
  exact ⟨q,.inr rfl,e.2,forced h.reverse c e.2⟩

theorem intersects {l : List I} (h : SamePair p.val q.val a b)
    (c : chain a b i j l = true) (f : a j ≠ b j)
    {t : Drawing E} (x : t.val i = a i) (y : t.val j = b j) :
    p.val i = t.val i ∨ p.val j = t.val j := by
  rcases h i with e|e
  · exact .inl (e.1.trans x.symm)
  have g := forced h.reverse c e.2
  rcases h j with u|u
  · exact (f (g.symm.trans u.2)).elim
  exact .inr (u.1.trans y.symm)

assert_kernel_only forced
assert_kernel_only endpoint
assert_kernel_only intersects
end
end TetraStereo.Clar.Six.Pure
