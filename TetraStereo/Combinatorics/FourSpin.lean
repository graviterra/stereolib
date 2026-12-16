import TetraStereo.Combinatorics.FourPanel

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S : Type} {k l : ℕ} {f g : (S → Bool) → ℝ}

def spin (b : Bool) : ℝ := if b then 1 else -1

def product (xs : List S) (w : S → Bool) := (xs.map (fun i => spin (w i))).prod

theorem nil_prod (w : S → Bool) : product [] w = 1 := rfl

theorem cons_prod (i : S) (xs : List S) (w : S → Bool) :
    product (i::xs) w = spin (w i) * product xs w := rfl

theorem prod_append (xs ys : List S) (w : S → Bool) :
    product (xs ++ ys) w = product xs w * product ys w := by
  simp [product]

theorem prod_map {T : Type} (u : S → T) (xs : List S) (w : T → Bool) :
    product (xs.map u) w = product xs (w ∘ u) := by
  simp [product,Function.comp_def]

theorem prod_flip (xs : List S) (w : S → Bool) :
    product xs (fun i => !w i) = (-1:ℝ)^xs.length * product xs w := by
  induction xs with
  | nil => simp [nil_prod]
  | cons i xs ih =>
    have s : spin (!w i) = -spin (w i) := by cases w i <;> simp [spin]
    rw [List.length_cons, pow_succ,cons_prod,s,ih,cons_prod]
    ring

theorem prod_order (xs : List S) : Order raw xs.length (product xs) := by
  induction xs with
  | nil => exact Order.const _
  | cons i xs ih =>
    have eq : (fun w : S → Bool => spin (w i)) = fun w => (2:ℝ)*raw i w - 1 := by
      funext w; cases h : w i <;> norm_num [spin,raw,h]
    have h : Order raw 1 (fun w : S → Bool => spin (w i)) := by
      rw [eq]
      exact ((Order.const 2).mul (Order.point i)).sub ((Order.const 1).raise (by decide))
    rw [List.length_cons, Nat.add_comm]
    exact h.mul ih

/-- Any algebraic order-k instrument is a linear combination of spin products. -/
inductive Expansion (k : ℕ) : ((S → Bool) → ℝ) → Prop
  | term (c : ℝ) (xs : List S) (h : xs.length ≤ k) :
      Expansion k (fun w => c * product xs w)
  | add : ∀ {f g}, Expansion k f → Expansion k g → Expansion k (fun w => f w + g w)
  | sub : ∀ {f g}, Expansion k f → Expansion k g → Expansion k (fun w => f w - g w)

theorem Expansion.times (h : Expansion k f) (t : Expansion l g) :
    Expansion (k+l) (fun w => f w * g w) := by
  induction h with
  | term c xs h =>
    induction t with
    | term d ys t =>
      simpa only [prod_append, mul_mul_mul_comm c d] using
        (Expansion.term (k := k+l) (c*d) (xs ++ ys) (by rw [List.length_append];omega))
    | add _ _ a b => simpa only [mul_add] using a.add b
    | sub _ _ a b => simpa only [mul_sub] using a.sub b
  | add _ _ a b => simpa only [add_mul] using a.add b
  | sub _ _ a b => simpa only [sub_mul] using a.sub b

theorem expand (h : Order raw k f) : Expansion k f := by
  induction h with
  | const c => simpa only [nil_prod,mul_one] using
      (Expansion.term (S := S) (k := 0) c [] le_rfl)
  | point i =>
    have eq : raw i = fun w => (1/2:ℝ) * product [i] w + (1/2:ℝ) * product [] w := by
      funext w; cases h : w i <;> norm_num [raw,cons_prod,nil_prod,spin,h]
    rw [eq]
    exact (Expansion.term (k := 1) _ [i] le_rfl).add (.term _ [] (Nat.zero_le 1))
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.times b
  | raise orig t a =>
    clear orig
    induction a with
    | term c xs u => exact .term _ _ (le_trans u t)
    | add _ _ b d => exact b.add d
    | sub _ _ b d => exact b.sub d

assert_kernel_only expand

end
end TetraStereo.Four
