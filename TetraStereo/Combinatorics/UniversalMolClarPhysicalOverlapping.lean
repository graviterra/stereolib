import TetraStereo.Combinatorics.UniversalMolClarPhysicalFamilies

/-! # Two overlapping spectator records determine the full Z table

For zero-magnetization ensembles, deleting a pair can hide
only the difference between the two assignments 01 and 10.
Two distinct deleted pairs meeting at one vertex cannot both
hide a nonzero difference. No graph assumption is needed.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Product Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {i j k : Sites I}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def Outside (A : Ens (Bits I) r) (B : Ens (Bits I) s) (i j : Sites I) :=
  ∀ z, read A (slice i j z eye) = read B (slice i j z eye)

omit [Fintype I] [DecidableEq I] in
theorem all_signs (i j : Sites I) (z : Bits I) :
    ∑ t, slice i j z (equator 1 t) = slice i j z eye := by
  funext x y
  have e := congrFun (congrFun (equator_povm (u := 1) (by simp)).2
    (localBits i j x)) (localBits i j y)
  simp only [sum_apply] at e
  simp only [sum_apply,slice]
  by_cases n : fixed i j z x ∧ fixed i j z y
  · simp only [if_pos n,e]
  simp only [if_neg n,sum_const_zero]

theorem Joint.outside (u : Joint A B i j) (h : i ≠ j) : Outside A B i j := by
  intro x
  have p : slice i j x eye = slice i j (pad h x).val eye := by
    funext v w
    have same (v) : fixed i j x v ↔ fixed i j (pad h x).val v := by
      have g := pad_fixed h x
      exact ⟨fun a k d e => (a k d e).trans (g k d e),
        fun a k d e => (a k d e).trans (g k d e).symm⟩
    rw [slice,slice,same v,same w]
  rw [p,←all_signs,read_many,read_many]
  refine sum_congr rfl fun t _ => ?_
  have d := ordinary h (pad h x,t)
  exact (congrArg (read A) d).trans ((u _).trans (congrArg (read B) d).symm)

def deficit (A : Ens (Bits I) r) (B : Ens (Bits I) s) (x : Bits I) :=
  gram A x x - gram B x x

theorem Outside.total (u : Outside A B i j) (h : i ≠ j) (z : Bits I) :
    ∑ p, deficit A B (embed i j z p) = 0 := by
  have g := u z
  rw [read_slice h,read_slice h] at g
  simp [eye] at g
  simp only [deficit,sum_sub_distrib,sub_eq_zero,g]

theorem four_deficits (d : Bool → Bool → ℂ) (x y : Bool)
    (s : ∑ p : Two, d p.1 p.2 = 0)
    (u : d false false = 0 ∧ d true true = 0 ∨
      d false true = 0 ∧ d true false = 0 ∧ (d false false = 0 ∨ d true true = 0))
    (n : d x y ≠ 0) : x ≠ y ∧ d (!x) (!y) ≠ 0 := by
  simp only [Two,Fintype.sum_prod_type,Fintype.sum_bool] at s
  rcases u with ⟨p,q⟩|⟨p,q,t|t⟩ <;> cases x <;> cases y <;>
    simp_all <;> grind

theorem Outside.nonzero (u : Outside A B i j) (h : i ≠ j)
    (a : Supported A) (b : Supported B) {z : Bits I} (v : deficit A B z ≠ 0) :
    z i ≠ z j ∧ deficit A B (turn i j z) ≠ 0 := by
  have d (x) (t : ∀ f, Balanced f → f x = 0) : deficit A B x = 0 := by
    rw [deficit,gram_left (fun l => t _ (a l)),gram_left (fun l => t _ (b l)),sub_self]
  rw [←put_turn h]
  refine four_deficits (fun x y => deficit A B (put i j z x y)) _ _ (u.total h z) ?_ ?_
  · rcases sections h z with g|g|g
    · exact .inl ⟨d _ (fun f e => (g f e).1),d _ (fun f e => (g f e).2)⟩
    · exact .inr ⟨d _ (fun f e => (g f e).1),d _ (fun f e => (g f e).2.1),
        .inl (d _ (fun f e => (g f e).2.2))⟩
    exact .inr ⟨d _ (fun f e => (g f e).1),d _ (fun f e => (g f e).2.1),
      .inr (d _ (fun f e => (g f e).2.2))⟩
  · simpa only [put_labels h] using v

theorem overlapping (a : Supported A) (b : Supported B)
    (m : i ≠ j) (n : i ≠ k) (p : j ≠ k)
    (u : Outside A B i j) (v : Outside A B i k) : SameZ A B := by
  intro x
  by_contra t
  have g : deficit A B x ≠ 0 := sub_ne_zero.mpr t
  have y := (v.nonzero n a b g).1
  have z := (v.nonzero n a b (u.nonzero m a b g).2).1
  simp only [turn,true_or,n.symm,p.symm,false_or,↓reduceIte] at z
  cases x i <;> cases x k <;> simp_all

theorem joint_z (a : Supported A) (b : Supported B)
    (m : i ≠ j) (n : i ≠ k) (p : j ≠ k)
    (u : Joint A B i j) (v : Joint A B i k) : SameZ A B :=
  overlapping a b m n p (u.outside m) (v.outside n)

assert_kernel_only Joint.outside
assert_kernel_only Outside.nonzero
assert_kernel_only overlapping
assert_kernel_only joint_z
end
end TetraStereo.Clar.Physical.Probe
