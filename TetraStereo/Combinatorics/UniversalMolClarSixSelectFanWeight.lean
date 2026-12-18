import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanColors

/-! # Cubical Fan weights require successively more distinct labels
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K : Type*} [Fintype K] {S : Finset J} {p : Node J}
  {c : Paint J K}

def cut (c : Paint J K) (b : Bool) (w : Value J) : Value J :=
  fun S p => if tint c S p = b then w S p else 0

def W (c : Paint J K) : ℕ → Value J
  | 0 => fun _ _ => 1
  | n+1 => bd (cut c true (W c n))

theorem bd_add (f g : Value J) : bd (f + g) = bd f + bd g := by
  funext S p
  simp only [bd,Pi.add_apply,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => add_add_add_comm ..

theorem cut_add (c : Paint J K) (w : Value J) :
    cut c true w + cut c false w = w := by
  funext S p
  simp only [cut,Pi.add_apply]
  cases tint c S p <;> simp

theorem closed (c : Paint J K) (n : ℕ) (S p) : bd (W c n) S p = 0 := by
  cases n
  · simp only [bd,W,twice,sum_const_zero]
  exact bd_bd _ _ _

theorem step (c : Paint J K) (n : ℕ) (b : Bool) :
    W c (n+1) = bd (cut c b (W c n)) := by
  cases b
  · funext S p
    have e := closed c n S p
    rw [←cut_add c (W c n),bd_add,Pi.add_apply] at e
    exact add_right_cancel (e.trans (twice _).symm)
  rfl

theorem tint_sub {T : Finset J} {q : Node J}
    (h : Proper c S p) (s : ∀ x, Vertex T q x → Vertex S p x)
    (e : (labels c S p).card ≤ (labels c T q).card) :
    tint c T q = tint c S p := by
  have sub : labels c T q ⊆ labels c S p := by
    intro k u
    obtain ⟨x,v,r⟩ := label_mem.mp u
    exact label_mem.mpr ⟨_,s x v,r⟩
  have r := pick_eq (eq_of_subset_of_card_le sub e)
  obtain ⟨x,v,k⟩ := label_mem.mp (pick_mem (c := c) (S := T) (p := q))
  exact (tint_of (fun a m b n => h a (s _ m) b (s _ n)) v k).trans
    (tint_of h (s _ v) (k.trans r)).symm

theorem many (n : ℕ) (h : Proper c S p) (t : W c n S p ≠ 0) :
    n < (labels c S p).card := by
  induction n generalizing S p with
  | zero => exact card_pos.mpr (exists_label c _ _)
  | succ n ih =>
    by_contra! x
    apply t
    let b := !(tint c S p)
    rw [step c n b,bd]
    have vanishes (T q) (s : ∀ y, Vertex T q y → Vertex S p y) :
        cut c b (W c n) T q = 0 := by
      by_cases k : W c n T q = 0
      · simp [cut,k]
      have u := ih (S := T) (p := q) (fun i v j w => h i (s _ v) j (s _ w)) k
      rw [cut,tint_sub h s (x.trans u)]
      simp [b]
    exact sum_eq_zero fun i m => by
      rw [vanishes _ _ (fun _ v => v.low),vanishes _ _ (fun _ v => v.high m),zero_add]

theorem vanishes {n : ℕ} (h : Proper c S p) (m : Fintype.card K ≤ n) :
    W c n S p = 0 := by
  by_contra t
  exact (many n h t).not_ge ((card_le_univ _).trans m)

assert_kernel_only step
assert_kernel_only vanishes
end
end TetraStereo.Clar.Six.Fan
