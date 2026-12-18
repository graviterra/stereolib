import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanWeight

/-! # The selector swaps signs under a reflected coloring
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K : Type*} {S R : Finset J} {p : Node J} {c : Paint J K} {N : ℕ}

def Reverses (c : Paint J K) (R : Finset J) (N : ℕ) (S : Finset J) (p : Node J) :=
  ∀ x, Vertex S p x → c (rev R N x) = ((c x).1,!(c x).2)

theorem Reverses.back (h : Reverses c R N S p) (g : InGrid N S p) :
    Reverses c R N S (mirror R N S p) := by
  intro x v
  have b := v.rev (g.mirror R) R
  rw [mirror_mirror _ g] at b
  have e := h _ b
  rw [rev_rev _ ((g.mirror _).vertex v)] at e
  conv_rhs => rw [e]
  simp

theorem Proper.reflect (h : Proper c S p) (g : InGrid N S p) (u : Reverses c R N S p) :
    Proper c S (mirror R N S p) := by
  intro x b y d e
  have a := b.rev (g.mirror R) R
  have f := d.rev (g.mirror R) R
  rw [mirror_mirror _ g] at a f
  have t := h _ a _ f
  simpa [u.back g x b,u.back g y d,e] using t

variable [Fintype K]

theorem Reverses.sub (h : Reverses c R N S p) (g : InGrid N S p) :
    labels c S p ⊆ labels c S (mirror R N S p) := by
  intro k m
  obtain ⟨x,v,r⟩ := label_mem.mp m
  exact label_mem.mpr ⟨_,v.rev g R,by rw [h _ v];exact r⟩

theorem swap (h : Proper c S p) (g : InGrid N S p) (u : Reverses c R N S p) :
    tint c S (mirror R N S p) = !(tint c S p) := by
  have q := (u.back g).sub (g.mirror R)
  rw [mirror_mirror _ g] at q
  have e := pick_eq (Subset.antisymm (u.sub g) q)
  obtain ⟨x,v,r⟩ := label_mem.mp (pick_mem (c := c) (S := S) (p := p))
  rw [tint_of h v r,tint_of (h.reflect g u) (v.rev g R) (by rw [u _ v];exact r.trans e),u _ v]

theorem reflected (h : Proper c S p) (g : InGrid N S p) (u : Reverses c R N S p)
    (n : ℕ) : W c n S (mirror R N S p) = W c n S p := by
  induction n generalizing S p with
  | zero => rfl
  | succ n ih =>
    rw [step c n true,bd]
    have eq (T q) (v : Proper c T q) (k : InGrid N T q) (r : Reverses c R N T q) :
        cut c true (W c n) T (mirror R N T q) = cut c false (W c n) T q := by
      simp only [cut,swap v k r,ih v k r]
      cases tint c T q <;> rfl
    rw [show bd (cut c true (W c n)) S p = bd (cut c false (W c n)) S p from
        congrFun (congrFun ((step c n true).symm.trans (step c n false)) S) p,bd]
    apply sum_congr rfl
    intro i m
    have lo := eq _ _ (h.low i) (g.low i) (fun x t => u x t.low)
    have hi := eq _ _ (h.high m) (g.high m) (fun x t => u x (t.high m))
    rw [mirror_low g m] at lo
    rw [mirror_high g m] at hi
    by_cases e : i ∈ R
    · rw [if_pos e] at lo hi
      rw [hi,lo,add_comm]
    rw [if_neg e] at lo hi
    rw [lo,hi]

theorem opposite (h : Proper c S p) (g : InGrid N S p) (u : Reverses c R N S p)
    (n : ℕ) :
    cut c true (W c n) S (mirror R N S p) = cut c false (W c n) S p := by
  simp only [cut,swap h g u,reflected h g u n]
  cases tint c S p <;> rfl

assert_kernel_only opposite
end
end TetraStereo.Clar.Six.Fan
