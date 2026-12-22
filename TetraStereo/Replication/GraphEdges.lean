import TetraStereo.Replication.ShapeCells
import TetraStereo.Replication.GraphBlocks

/-!
# From short-word obstructions to finitely many pairs of losses

The two probes corresponding to an edge admit an open interval of winning
ratios. It lies in one of the cells of the two-probe budget. Enlarging
the interval to this cell preserves every prohibited word.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

def budget (q : ℕ) : Shape.Budget := ⟨1,1,q+1,one_pos,one_pos,by omega,by omega⟩

def Blocks (q : ℕ) (l k : ℝ) : Prop :=
  ∀ m n : ℕ, m+n ≤ q+1 → (m:ℝ) ≤ l*n ∨ (n:ℝ) ≤ k*m

/-- Ordered as (count on the second vertex, count on the first). -/
def Pattern (q : ℕ) (l k : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c

theorem Pattern.cell {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Cell l k := by
  obtain ⟨s,hl,hk⟩ := h
  exact ⟨s.b,s.a,s.c,s.d,s.ha,s.hd,s.det,hl,hk⟩

theorem Pattern.swap {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Pattern q k l := by
  obtain ⟨s,hl,hk⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl⟩

theorem Pattern.blocks {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Blocks q l k := by
  obtain ⟨s,hl,hk⟩ := h
  intro m n hm
  rcases s.excludes n m (by simpa [budget,add_comm] using hm) with e|e
  · left
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.a by exact_mod_cast s.ha)
    have z : (s.a:ℝ)*m ≤ (s.b:ℝ)*n := by exact_mod_cast e
    rw [← hl] at z
    linarith
  · right
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.d by exact_mod_cast s.hd)
    have z : (s.d:ℝ)*n ≤ (s.c:ℝ)*m := by exact_mod_cast e
    rw [← hk] at z
    linarith

theorem pure (q : ℕ) : Pattern q q 0 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,by simp,by simp⟩ <;>
    simp only [budget, one_mul] <;> omega

theorem refine_pair {q : ℕ} {l k x y : ℝ} (hb : Blocks q l k)
    (hx : 0 < x) (hy : 0 < y) (hl : l*y < x) (hk : k*x < y) :
    ∃ u v, Pattern q u v ∧ u ≤ l ∧ v ≤ k := by
  obtain ⟨s,h₁,h₂⟩ := Shape.cover (budget q) hy.le hx.le
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.ha
  have hd : (0:ℝ) < s.d := by exact_mod_cast s.hd
  refine ⟨(s.b:ℝ)/s.a,(s.c:ℝ)/s.d,
    ⟨s,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hd.ne'⟩, (div_le_iff₀ ha).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · rcases hb s.b s.a (by simpa [budget,add_comm] using s.left) with w|w
    · exact w
    · have pb : 0 < (s.b:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact ha.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hx.le, mul_lt_mul_of_pos_right hk pb]
  · rcases hb s.d s.c (by simpa [budget,add_comm] using s.right) with w|w
    · have pc : 0 < (s.c:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact hd.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hy.le, mul_lt_mul_of_pos_right hl pc]
    · exact w

variable {I : Type*} [Fintype I]

/-- q + 1 is the maximum prohibited length. Zero encodes a nonedge. -/
structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

def Form (G : Graph I) (L : I → I → ℝ) : Prop :=
  (∀ i, L i i = 0) ∧ ∀ i j, Pattern (G.q i j) (L i j) (L j i)

theorem refine_table (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hs : step U x ≤ x) (hx : 0 ≤ x)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ step L x ≤ x := by
  have strict (i j : I) : U i j * x j < x i := by
    have e := single_le_sum (s := univ) (f := fun r => U i r * x r)
      (fun r _ => mul_nonneg (hn i r) (hx r)) (mem_univ j)
    linarith [show 1 + ∑ r, U i r * x r ≤ x i from hs i]
  have hp (i : I) : 0 < x i := lt_of_le_of_lt (mul_nonneg (hn i i) (hx i)) (strict i i)
  have get (i j : I) :
      ∃ u v, Pattern (G.q i j) u v ∧ u ≤ U i j ∧ v ≤ U j i := by
    by_cases he : i = j
    · subst j
      exact ⟨0,0,by simpa [G.diag] using pure 0, hn i i,hn i i⟩
    exact refine_pair (hb i j he) (hp i) (hp j) (strict i j) (strict j i)
  choose u v hv using get
  let f := Fintype.equivFin I
  let L := fun i j => if f i < f j then u i j else if f j < f i then v j i else 0
  have diag (i) : L i i = 0 := by simp [L]
  have forward (i j : I) (e : f i < f j) : Pattern (G.q i j) (L i j) (L j i) := by
    simpa [L,e,not_lt.mpr e.le] using (hv i j).1
  refine ⟨L,⟨diag, ?_⟩, ?_⟩
  · intro i j
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact forward i j a
    · have z := f.injective a
      subst j
      simpa [G.diag,diag] using pure 0
    · rw [G.symm]
      exact (forward j i a).swap
  · intro i
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (show L i j ≤ U i j from ?_) (hx j))) (hs i)
    unfold L
    split
    · exact (hv i j).2.1
    split
    · exact (hv j i).2.2
    · exact hn i j

#print axioms Pattern.blocks
#print axioms refine_pair
#print axioms refine_table
end Replication.GraphMargin
