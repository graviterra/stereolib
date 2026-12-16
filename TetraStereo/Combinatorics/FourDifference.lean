import TetraStereo.Combinatorics.FourResults

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S : Type} [DecidableEq S] {k : ℕ} {f : (S → Bool) → ℝ}
def put (i : S) (w : S → Bool) := fun j => if j = i then true else w j
def unset (i : S) (w : S → Bool) := fun j => if j = i then false else w j
def diff (i : S) (f : (S → Bool) → ℝ) := fun w => f (put i w) - f (unset i w)

theorem substitute (i : S) (b : Bool) (h : Order raw k f) :
    Order raw k (fun w => f (fun j => if j = i then b else w j)) := by
  induction h with
  | const => exact .const _
  | point j =>
    by_cases eq : j = i
    · have a : (fun w : S → Bool => raw j (fun m => if m = i then b else w m)) = fun _ => (if b then 1 else 0) := by funext w; simp [raw,eq]
      rw [a];exact (Order.const _).raise (by decide)
    have a : (fun w : S → Bool => raw j (fun m => if m = i then b else w m)) = raw j := by funext w; simp [raw,eq]
    rw [a]; exact .point _
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | raise _ t a => exact a.raise t

theorem drop_order (i : S) (h : Order raw k f) :
    Order raw (k-1) (diff i f) ∧ (k = 0 → ∀ w, f (put i w) = f (unset i w)) := by
  induction h with
  | const c => exact ⟨.const (c-c),fun _ _ => rfl⟩
  | point j =>
    -- Setting a bit to one and subtracting its unchanged value still has
    -- degree one. Instead take the difference between its two settings.
    by_cases e : i = j
    · subst j
      have r : diff i (raw i) = fun _ => 1 := by funext w; simp [diff,raw,put,unset]
      rw [r];exact ⟨.const _,by simp⟩
    have r : diff i (raw j) = fun _ => 0 := by funext w; simp [diff,raw,put,unset,Ne.symm e]
    rw [r];exact ⟨.const _,by simp⟩
  | @add k f g _ _ a b =>
    have eq : diff i (fun w => f w + g w) = fun w => diff i f w + diff i g w := by
      funext w;unfold diff;ring
    rw [eq]
    exact ⟨a.1.add b.1,fun t w => by simp only [a.2 t w,b.2 t w]⟩
  | @sub k f g _ _ a b =>
    have eq : diff i (fun w => f w - g w) = fun w => diff i f w - diff i g w := by
      funext w;unfold diff;ring
    rw [eq]
    exact ⟨a.1.sub b.1,fun t w => by simp only [a.2 t w,b.2 t w]⟩
  | @mul k l f g u v a b =>
    constructor
    · have eq : diff i (fun w => f w * g w) = fun w =>
          diff i f w * g (put i w) + f (unset i w) * diff i g w := by
        funext w;unfold diff;ring
      rw [eq]
      apply Order.add
      · by_cases e : k = 0
        · have t : (fun w => diff i f w * g (put i w)) = fun _ => 0 := by
            funext w; simp only [diff,a.2 e w,sub_self,zero_mul]
          rw [t]; exact (Order.const _).raise (Nat.zero_le _)
        exact (a.1.mul (substitute i true v)).raise (by omega)
      by_cases e : l = 0
      · have t : (fun w => f (unset i w) * diff i g w) = fun _ => 0 := by
          funext w; simp only [diff,b.2 e w,sub_self,mul_zero]
        rw [t]; exact (Order.const _).raise (Nat.zero_le _)
      exact ((substitute i false u).mul b.1).raise (by omega)
    intro e w
    simp only [a.2 (by omega) w,b.2 (by omega) w]
  | raise _ l a => exact ⟨a.1.raise (by omega),fun t => a.2 (by omega)⟩

theorem fifth (a b c d e : S) (h : Order raw 4 f) (x : S → Bool) :
    diff e (diff d (diff c (diff b (diff a f)))) x = 0 := by
  have t := (drop_order e (drop_order d (drop_order c (drop_order b
    (drop_order a h).1).1).1).1).2 rfl x
  exact sub_eq_zero.mpr t

assert_kernel_only fifth

end
end TetraStereo.Four
