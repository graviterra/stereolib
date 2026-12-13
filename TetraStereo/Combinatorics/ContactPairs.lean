import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import TetraStereo.Combinatorics.ContactDefect

/-! # Counting pairs forced by a single defect

Count directed pairs of extra words by their difference. A bad edge
forces four pairs in each endpoint direction. Two bad edges incident
to one vertex of a nonzero coset force at least six in that direction.
These estimates suffice after averaging over all translates of the
defective plane. The zero difference receives a bookkeeping weight of
four in place of the excluded diagonal pairs.
-/

namespace TetraStereo.Combinatorics.ContactPairs

open Finset ContactDefect
open scoped Classical

variable {I : Type*} {V : Submodule ℝ (I → ℝ)} {C : AddSubgroup (Word I)}
  {X : Word I → I → ℤ} {u v w a b t : Word I} {F : Finset (Word I)}

private theorem twice (x : Word I) : x+x = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (x i)

private theorem turn (x y : Word I) : x+y+y = x := by rw [add_assoc,twice,add_zero]

private theorem cancel (x y z : Word I) : x+y+(x+z) = y+z := by
  rw [add_add_add_comm,twice,zero_add]

private theorem toggle (u : Word I) (i j : Bool) :
    (if i then u else 0) + (if j then u else 0) = if i ^^ j then u else 0 := by
  cases i <;> cases j <;> simp [twice]

private theorem corner_add (u v : Word I) (d e : Bool × Bool) :
    corner u v d + corner u v e = corner u v (d.1 ^^ e.1,d.2 ^^ e.2) := by
  unfold corner
  rw [add_add_add_comm,toggle,toggle]

noncomputable def hits (F : Finset (Word I)) (u : Word I) :=
  F.filter fun x => x+u ∈ F

noncomputable def weight (F : Finset (Word I)) (u : Word I) :=
  if u = 0 then 4 else (hits F u).card

private theorem stable {x : Word I} (hx : x ∈ hits F u) : x+u ∈ hits F u := by
  obtain ⟨h,k⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨k,by rw [turn]; exact h⟩

private theorem square (cover : ∀ x, Extra V C x → x ∈ F) (r : Rectangle V C u v) :
    ∃ m : Word I, let A := univ.image (fun d => m + corner u v d)
                  A.card = 4 ∧ A ⊆ hits F u ∧ ∀ x ∈ A, x+u ∈ A := by
  obtain ⟨m,inj,extra⟩ := r
  let A := univ.image (fun d => m + corner u v d)
  have closed (x) (hx : x ∈ A) : x+u ∈ A := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    have e : corner u v (true,false) = u := by simp [corner]
    rw [add_assoc,← show corner u v d + corner u v (true,false) = corner u v d + u
      from congrArg _ e,corner_add]
    exact mem_image_of_mem _ (mem_univ _)
  have sub : A ⊆ F := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    exact cover _ (extra d)
  refine ⟨m,?_,fun x hx => mem_filter.mpr ⟨sub hx,sub (closed x hx)⟩,closed⟩
  rw [card_image_of_injective _ inj,card_univ]
  decide

theorem four (cover : ∀ x, Extra V C x → x ∈ F) (r : Rectangle V C u v) :
    4 ≤ weight F u := by
  obtain ⟨m,size,sub,_⟩ := square cover r
  unfold weight
  split
  · exact le_rfl
  · exact size ▸ card_le_card sub

private theorem exhausted {A : Finset (Word I)} (size : A.card = 4)
    (sub : A ⊆ hits F u) (closed : ∀ x ∈ A, x+u ∈ A)
    (nz : u ≠ 0) (few : (hits F u).card < 6) : hits F u ⊆ A := by
  intro x hx
  by_contra out
  have out' : x+u ∉ A := fun e => out (by simpa only [turn] using closed _ e)
  have ne : x+u ≠ x := fun e => nz (add_left_cancel (e.trans (add_zero x).symm))
  have sub' : insert (x+u) (insert x A) ⊆ hits F u :=
    insert_subset (stable hx) (insert_subset hx sub)
  have bound := card_le_card sub'
  rw [card_insert_of_notMem (by simp [ne,out']),card_insert_of_notMem out,size] at bound
  omega

/-- Distinct planes sharing a direction contribute at least six
directed pairs in that direction. -/
theorem six (cover : ∀ x, Extra V C x → x ∈ F)
    (r : Rectangle V C u v) (s : Rectangle V C u w)
    (nz : u ≠ 0) (outside : ∀ d, w ≠ corner u v d) : 6 ≤ weight F u := by
  rw [weight,if_neg nz]
  by_contra! few
  obtain ⟨m,size,sub,closed⟩ := square cover r
  have all := exhausted size sub closed nz few
  obtain ⟨n,_,sub',_⟩ := square cover s
  have contained (d) := all (sub' (mem_image_of_mem _ (mem_univ d)))
  have h₁ := contained (false,false)
  have h₂ := contained (false,true)
  rw [show corner u w (false,false) = 0 by simp [corner],add_zero] at h₁
  rw [show corner u w (false,true) = w by simp [corner]] at h₂
  obtain ⟨d,_,hd⟩ := mem_image.mp h₁
  obtain ⟨e,_,he⟩ := mem_image.mp h₂
  apply outside (d.1 ^^ e.1,d.2 ^^ e.2)
  rw [← corner_add,← cancel m,hd,he,← add_assoc,twice,zero_add]

private theorem reverse (bad : Bad C X a b) : Bad C X b a := by
  have eq : edge X b a = edge X a b := by
    funext i
    rw [edge,edge,add_comm (X b i),add_comm b a]
  unfold Bad
  rw [eq]
  exact bad

private theorem cycle (bad : Bad C X a b) : Bad C X (a+b) a := by
  apply reverse
  have eq : edge X a (a+b) = edge X a b := by
    funext i
    rw [edge,edge,← add_assoc a a b,twice,zero_add,add_right_comm]
  unfold Bad
  rw [eq]
  exact bad

/-- A direction with fewer than four witnesses cannot be incident
to a bad edge. Thus every triangle containing it has a bad opposite
edge. Two such triangles force six witnesses for the next direction. -/
theorem rich (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b)
    (ht : t ∈ C) (low : weight F t < 4) : 6 ≤ weight F (t+a) := by
  obtain ⟨na,nb,ne⟩ := independent h ha hb bad
  have nt : t ≠ 0 := by
    rintro rfl
    simp [weight] at low
  have eq (x : Word I) : t+(t+x) = x := by rw [← add_assoc,twice,zero_add]
  have no (x : Word I) (r : Rectangle V C t x) : False := low.not_ge (four cover r)
  have hab : a+b ∈ C := C.add_mem ha hb
  have ta := C.add_mem ht ha
  have tb := C.add_mem ht hb
  have tc := C.add_mem ht hab
  have ab : t+a ≠ t+b := fun e => ne (add_left_cancel e)
  have ac : t+a ≠ t+(a+b) := fun e =>
    nb (add_left_cancel ((add_left_cancel e).symm.trans (add_zero a).symm))
  have bc : t+b ≠ t+(a+b) := fun e =>
    na (add_right_cancel ((add_left_cancel e).symm.trans (zero_add b).symm))
  obtain ⟨e₁,r⟩ : Bad C X (t+a) (t+b) ∧ Rectangle V C (t+a) (t+b) := by
    rcases coset_triangle h ht ta tb bad ab (.inl (eq a)) (.inr (.inl (eq b))) with z | z | z
    · exact (no _ z.2).elim
    · exact (no _ z.2).elim
    · exact z
  obtain ⟨e₂,s⟩ : Bad C X (t+a) (t+(a+b)) ∧ Rectangle V C (t+a) (t+(a+b)) := by
    rcases coset_triangle h ht ta tc bad ac (.inl (eq a)) (.inr (.inr (eq (a+b)))) with z | z | z
    · exact (no _ z.2).elim
    · exact (no _ z.2).elim
    · exact z
  have nz := (independent h ta tc e₂).2.1
  apply six cover r s (independent h ta tb e₁).1
  have diag : t+(a+b) ≠ a+b := fun e => nt (add_right_cancel (e.trans (zero_add _).symm))
  rintro ⟨_|_,_|_⟩ <;> simp [corner,nz,bc.symm,ac.symm,cancel,diag]

private theorem low_sum (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) (ht : t ∈ C) (low : weight F t < 4) :
    18 ≤ weight F (t+a) + weight F (t+b) + weight F (t+(a+b)) := by
  have x := rich h cover ha hb bad ht low
  have y := rich h cover hb ha (reverse bad) ht low
  have z := rich h cover (C.add_mem ha hb) ha (cycle bad) ht low
  omega

theorem translate (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) (ht : t ∈ C) :
    16 ≤ weight F t + weight F (t+a) + weight F (t+b) + weight F (t+(a+b)) := by
  by_cases x : weight F t < 4
  · have := low_sum h cover ha hb bad ht x
    omega
  by_cases y : weight F (t+a) < 4
  · have e := low_sum h cover ha hb bad (C.add_mem ht ha) y
    rw [turn,add_assoc t a b,← add_assoc (t+a) a b,turn] at e
    omega
  by_cases z : weight F (t+b) < 4
  · have e := low_sum h cover ha hb bad (C.add_mem ht hb) z
    rw [add_right_comm t b a,add_assoc t a b,turn,← add_assoc (t+b) a b,
      add_right_comm t b a,turn] at e
    omega
  by_cases h₀ : weight F (t+(a+b)) < 4
  · have e := low_sum h cover ha hb bad (C.add_mem ht (C.add_mem ha hb)) h₀
    rw [turn t (a+b),← add_assoc t a b,add_right_comm t a b,turn,add_right_comm t b a,turn] at e
    omega
  omega

variable [Fintype C]

/-- Each codeword occurs once in each of the four positions of the
translated plane. No choice of coset representatives is necessary. -/
theorem lower (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) :
    4 * Fintype.card C ≤ ∑ t : C, weight F t := by
  let a' : C := ⟨a,ha⟩
  let b' : C := ⟨b,hb⟩
  let g := fun t : C => weight F t
  have step (t : C) (_ : t ∈ univ) : 16 ≤ g t + g (t+a') + g (t+b') + g (t+(a'+b')) :=
    translate h cover ha hb bad t.property
  have shift (x : C) : (∑ t, g (t+x)) = ∑ t, g t :=
    Fintype.sum_equiv (Equiv.addRight x) _ g fun _ => rfl
  have bound := sum_le_sum step
  simp only [sum_add_distrib,shift,sum_const,card_univ,smul_eq_mul] at bound
  change 4 * Fintype.card C ≤ ∑ t, g t
  omega

/-- Apart from the zero-direction allowance, every counted pair is
an ordered pair of distinct elements of F. -/
theorem upper (F : Finset (Word I)) (C : AddSubgroup (Word I)) [Fintype C] :
    (∑ t : C, weight F t) ≤ F.card * (F.card - 1) + 4 := by
  let p := fun x : Word I => fun t : C => t ≠ 0 ∧ x + t.val ∈ F
  have split (t : C) : weight F t = (∑ x ∈ F, if p x t then 1 else 0) +
      (if t = 0 then 4 else 0) := by
    by_cases z : t = 0
    · subst t
      simp [weight,p]
    · have nz : t.val ≠ 0 := fun eq => z (Subtype.ext eq)
      simp [p,z,weight,nz,hits]
  have each (x) (hx : x ∈ F) : (∑ t : C, if p x t then 1 else 0) ≤ F.card - 1 := by
    rw [← card_filter,← card_erase_of_mem hx]
    apply card_le_card_of_injOn (fun t : C => x + t.val)
    · intro t ht
      obtain ⟨ne,inside⟩ := (mem_filter.mp ht).2
      refine mem_erase.mpr ⟨?_,inside⟩
      intro eq
      exact ne (Subtype.ext (add_left_cancel (eq.trans (add_zero x).symm)))
    · intro t _ s _ eq
      exact Subtype.ext (add_left_cancel eq)
  have sum := sum_le_sum each
  simp only [sum_const,smul_eq_mul] at sum
  simp only [split,sum_add_distrib]
  rw [sum_comm]
  simpa using Nat.add_le_add_right sum 4

/-- A single defect forces at least twice the number of nonzero
codewords in unordered pairs of extra masks. -/
theorem pairs (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) :
    2 * Fintype.card C - 2 ≤ F.card.choose 2 := by
  have bound := (lower h cover ha hb bad).trans (upper F C)
  rw [Nat.choose_two_right]
  omega

theorem exponential {k : ℕ} (size : Fintype.card C = 2^k)
    (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) :
    2^(k+1) - 2 ≤ F.card.choose 2 := by
  rw [pow_succ,← size,mul_comm]
  exact pairs h cover ha hb bad

theorem threshold {k : ℕ} (size : Fintype.card C = 2^k) (rank : 3 ≤ k)
    (h : Lifts V C X) (cover : ∀ x, Extra V C x → x ∈ F)
    (ha : a ∈ C) (hb : b ∈ C) (bad : Bad C X a b) :
    6 ≤ F.card ∧ (F.card = 6 → k = 3) := by
  have bound := exponential size h cover ha hb bad
  constructor
  · by_contra! small
    have up : F.card.choose 2 ≤ 10 := (Nat.choose_le_choose 2
      (show F.card ≤ 5 by omega)).trans (by decide)
    have lo : 16 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ k+1 by omega)
    omega
  · intro eq
    by_contra ne
    have up : F.card.choose 2 ≤ 15 := by rw [eq]; decide
    have lo : 32 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 5 ≤ k+1 by omega)
    omega

assert_kernel_only TetraStereo.Combinatorics.ContactPairs.four
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.six
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.rich
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.translate
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.lower
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.upper
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.pairs
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.exponential
assert_kernel_only TetraStereo.Combinatorics.ContactPairs.threshold

end TetraStereo.Combinatorics.ContactPairs
