import TetraStereo.Gaussian.ShearPolynomial
import TetraStereo.Gaussian.ShearCube
import TetraStereo.Gaussian.HatEnd

/-!
# Graviterra — integral polynomial invertibility on the actual function space

Take the product of the exterior tensor modules over any nonempty finite
set of frames, including the original 168 copies. Use depth N = n+1 and
m = 2N⁴, so every stage has positive logarithmic size. No particular choice
of the free ultrafilter is needed.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial Filter Topology Hat

section
variable {V : Type} [AddCommGroup V] (I : Type)

/-- Apply the same endomorphism on each of the frame components. -/
def repeatFrame : AddMonoid.End V →+* AddMonoid.End (I → V) where
  toFun A := {
    toFun := fun x i => A (x i)
    map_zero' := funext fun _ => map_zero A
    map_add' := fun _ _ => funext fun _ => map_add A _ _ }
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem repeatFrame_apply (A : AddMonoid.End V) (x : I → V) (i : I) :
    repeatFrame I A x i = A (x i) := rfl

theorem repeatFrame_aeval (A : AddMonoid.End V) (p : ℤ[X]) :
    aeval (repeatFrame I A) p = repeatFrame I (aeval A p) :=
  aeval_algHom_apply (RingHom.toIntAlgHom (S := AddMonoid.End (I → V))
    (repeatFrame (V := V) I)) A p

theorem repeatFrame_bij (A : AddMonoid.End V) (h : Function.Bijective A) :
    Function.Bijective (repeatFrame I A) := by
  refine ⟨fun x y e => funext fun i => h.1 (congrFun e i), ?_⟩
  intro y
  exact ⟨fun i => (h.2 (y i)).choose, funext fun i => (h.2 (y i)).choose_spec⟩

theorem defect_repeatFrame [Finite I] [Nonempty I] (A : AddMonoid.End V) :
    defect (repeatFrame I A) = defect A := by
  let e : (repeatFrame I A).ker ≃ (I → A.ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun (AddMonoidHom.mem_ker.mp x.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val,
        funext fun i => AddMonoidHom.mem_ker.mp (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold defect
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, mul_div_mul_left _ _ (by exact_mod_cast (Nat.card_pos (α := I)).ne')]

end

abbrev depth (n : ℕ) := n + 1
def slots (n : ℕ) := 2 * (depth n)^4
abbrev Core (n : ℕ) := Stage (depth n) (slots n)
abbrev Alphabet (I : Type) (n : ℕ) := I → Core n

instance core_fintype (n : ℕ) : Fintype (Core n) := Fintype.ofFinite _
instance core_nontrivial (n : ℕ) : Nontrivial (Core n) := by
  apply Finite.one_lt_card_iff_nontrivial.mp
  rw [card_stage]
  exact one_lt_pow₀ (by decide) (by unfold depth; positivity)

theorem slots_diverge : Tendsto slots atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_add_atTop_nat 1)
  intro n
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

/-- The original function-space system on an arbitrary finite nonempty frame set. -/
def gaussian : System where
  V := Alphabet I
  fin := fun _ => Fintype.ofFinite _
  nt := fun _ => inferInstance
  U := u
  cofinal := hu

abbrev Gaussian := Space (gaussian I u hu)

def stageShear : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (U (depth n) (slots n))

def stageCube : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (L (depth n) (slots n))

def shear := liftEnd (gaussian I u hu) (stageShear I u hu)
def cuber := liftEnd (gaussian I u hu) (stageCube I u hu)

theorem regular : Regular (gaussian I u hu) (stageShear I u hu) := by
  intro p hp
  have h := polynomial_tendsto (tendsto_add_atTop_nat 1) slots_diverge hp
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (aeval (U (depth n) (slots n)) p) =
    defect (aeval (repeatFrame I (U (depth n) (slots n))) p)
  rw [repeatFrame_aeval, defect_repeatFrame]

/-- Every nonzero integral polynomial is bijective, on the actual quotient. -/
theorem integral_bijective (p : ℤ[X]) (hp : p ≠ 0) :
    Function.Bijective (aeval (shear I u hu) p) :=
  regular_bijective _ _ (regular I u hu) p hp

theorem shear_bijective : Function.Bijective (shear I u hu) := by
  simpa only [aeval_X] using integral_bijective I u hu X X_ne_zero

theorem cuber_bijective : Function.Bijective (cuber I u hu) := by
  apply liftEnd_bijective
  apply tendsto_const_nhds.congr
  intro n
  change 0 = defect (repeatFrame I (L (depth n) (slots n)))
  rw [defect_repeatFrame]
  have h := null_inj _ (L_bij (depth n) (slots n)).1
  unfold null at h
  simp only [defect, h, Nat.cast_one, Real.log_one, zero_div]

private theorem repeat_cube {V : Type} [AddCommGroup V] (F : Type) (A B : AddMonoid.End V)
    (h : B * A = A^3 * B) :
    repeatFrame F B * repeatFrame F A = (repeatFrame F A)^3 * repeatFrame F B := by
  rw [← map_pow, ← map_mul, ← map_mul, h]

private theorem transport_cube {S : Hat.System} {A B : Operators S}
    (h : ∀ n, B n * A n = A n ^ 3 * B n) :
    liftEnd S B * liftEnd S A = (liftEnd S A)^3 * liftEnd S B := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Hat.onto S x
  change liftEnd S B (liftEnd S A (realize S f)) =
    liftEnd S A (liftEnd S A (liftEnd S A (liftEnd S B (realize S f))))
  simp only [liftEnd_apply]
  apply congrArg
  funext n w
  exact DFunLike.congr_fun (h n) (f n w)

/-- The cubing identity holds as an operator identity before and after
passage to the function quotient. -/
theorem cuber_shear :
    cuber I u hu * shear I u hu = (shear I u hu)^3 * cuber I u hu := by
  exact transport_cube (S := gaussian I u hu) (A := stageShear I u hu) (B := stageCube I u hu)
    fun n => repeat_cube I _ _ (cube (depth n) (slots n))

private theorem repeat_shift {V : Type} [AddCommGroup V] (F : Type) (A : AddMonoid.End V)
    (a : ℤ) : repeatFrame F A - (a : AddMonoid.End (F → V)) =
       repeatFrame F (A - (a : AddMonoid.End V)) := rfl

/-- Any sequence of scalar residues has full limiting separation.
This assertion is at the finite-stage rank level and permits dependence
on n of the scalar chosen to minimize the distance. -/
theorem full_separation (a : ℕ → ℤ) :
    Tendsto (fun n => defect (stageShear I u hu n -
      (a n : AddMonoid.End ((gaussian I u hu).V n)))) (along (gaussian I u hu)) (𝓝 0) := by
  have h := shift_tendsto (tendsto_add_atTop_nat 1) slots_diverge a
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (U (depth n) (slots n) - (a n : AddMonoid.End (Core n))) =
    defect (repeatFrame I (U (depth n) (slots n)) - (a n : AddMonoid.End (Alphabet I n)))
  rw [repeat_shift, defect_repeatFrame]

#print axioms regular
#print axioms integral_bijective
#print axioms shear_bijective
#print axioms cuber_bijective
#print axioms cuber_shear
#print axioms full_separation

end Graviterra.Shear
end
