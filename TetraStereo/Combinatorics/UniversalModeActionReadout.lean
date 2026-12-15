import TetraStereo.Combinatorics.UniversalModeAction

/-!
# When simultaneous pair readings retain a higher-order difference

At the first distinguishing support, comparing signs on the edges of a
graph either preserves the entire difference on each output fiber or
erases the difference on every fiber. The exact condition is that every
mask constant on edges has even weight. It applies to any finite symmetry
group acting on the labelled sites.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Action
open Necklace (weight)

variable {G I J : Type} [Group G] [Fintype G] [MulAction G I]
variable [Fintype J] [DecidableEq J]

def paritySign (x : J → Bool) : ℤ := (-1)^weight x

omit [DecidableEq J] in
theorem sign_product (x : J → Bool) :
    paritySign x = ∏ j, (if x j then (-1:ℤ) else 1) := by
  rw [← Finset.prod_filter]
  simp [Finset.prod_const,paritySign,weight]

def flipBy (u : J → Bool) : (J → Bool) ≃ (J → Bool) where
  toFun x := fun i => x i ^^ u i
  invFun x := fun i => x i ^^ u i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [DecidableEq J] in
theorem sign_flip (u x : J → Bool) :
    paritySign (flipBy u x) = paritySign x * paritySign u := by
  rw [sign_product,sign_product,sign_product,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (if (x i ^^ u i) then (-1:ℤ) else 1) = _
  cases x i <;> cases u i <;> simp

def agrees (L : List (J × J)) (x y : J → Bool) : Prop :=
  ∀ e ∈ L, (x e.1 ^^ x e.2) = (y e.1 ^^ y e.2)

def invisible (L : List (J × J)) (u : J → Bool) := ∀ e ∈ L, u e.1 = u e.2

omit [Fintype J] [DecidableEq J] in
theorem agrees_flip {L : List (J × J)} {u : J → Bool} (h : invisible L u)
    (x y : J → Bool) : agrees L (flipBy u x) y ↔ agrees L x y := by
  have eq (e : J × J) (he : e ∈ L) :
      (flipBy u x e.1 ^^ flipBy u x e.2) = (x e.1 ^^ x e.2) := by
    change ((x e.1 ^^ u e.1) ^^ (x e.2 ^^ u e.2)) = _
    rw [h e he]
    cases x e.1 <;> cases x e.2 <;> cases u e.2 <;> rfl
  exact forall_congr' (fun e => forall_congr' fun he => by rw [eq e he])

omit [Fintype J] [DecidableEq J] in
theorem mask_of_agrees {L : List (J × J)} {x y : J → Bool} (h : agrees L x y) :
    invisible L (flipBy y x) := by
  intro e he
  have a := h e he
  change (x e.1 ^^ y e.1) = (x e.2 ^^ y e.2)
  revert a
  cases x e.1 <;> cases x e.2 <;> cases y e.1 <;> cases y e.2 <;> decide

variable {s t : I → Bool} {r : J → I} {L : List (J × J)}

open scoped Classical

noncomputable def outputDelta (G : Type) [Group G] [Fintype G] [MulAction G I]
    (s t : I → Bool) (r : J → I) (L : List (J × J)) (y : J → Bool) : ℤ :=
  ∑ x, if agrees L x y then delta G s t r x else 0

theorem AgreeBelow.erased (h : AgreeBelow G s t r)
    {u : J → Bool} (mask : invisible L u) (odd : Odd (weight u)) (y : J → Bool) :
    outputDelta G s t r L y = 0 := by
  let f := fun x => if agrees L x y then delta G s t r x else 0
  have eq (x : J → Bool) : f (flipBy u x) = -f x := by
    have a : paritySign u = -1 := odd.neg_one_pow
    unfold f
    rw [agrees_flip mask,h.parity (flipBy u x),h.parity x]
    change (if agrees L x y then paritySign (flipBy u x)*_ else _) =
      -(if agrees L x y then paritySign x*_ else _)
    rw [sign_flip,a]
    split <;> ring
  have g := Equiv.sum_comp (flipBy u) f
  simp only [eq,Finset.sum_neg_distrib] at g
  change ∑ x, f x = 0
  omega

theorem AgreeBelow.retained (h : AgreeBelow G s t r)
    (even : ∀ u, invisible L u → Even (weight u)) (y : J → Bool) :
    outputDelta G s t r L y =
      ((Finset.univ.filter fun x => agrees L x y).card : ℤ) * delta G s t r y := by
  have eq (x : J → Bool) (g : agrees L x y) : delta G s t r x = delta G s t r y := by
    have e : paritySign (flipBy y x) = 1 := (even _ (mask_of_agrees g)).neg_one_pow
    rw [sign_flip] at e
    have sq : paritySign y * paritySign y = 1 := by
      unfold paritySign
      rw [neg_one_pow_eq_ite]
      split <;> simp
    have f : paritySign x = paritySign y := by
      rw [← one_mul (paritySign y),← e,mul_assoc,sq,mul_one]
    rw [h.parity x,h.parity y]
    exact congrArg (· * delta G s t r (fun _ => false)) f
  rw [outputDelta,← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun x hx => eq x (Finset.mem_filter.mp hx).2)]
  simp

assert_kernel_only sign_product
assert_kernel_only sign_flip
assert_kernel_only agrees_flip
assert_kernel_only mask_of_agrees
assert_kernel_only AgreeBelow.erased
assert_kernel_only AgreeBelow.retained
end TetraStereo.Combinatorics.Universal.Mode.Action
