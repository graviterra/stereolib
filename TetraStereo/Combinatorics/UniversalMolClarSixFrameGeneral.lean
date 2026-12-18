import TetraStereo.Combinatorics.UniversalMolClarSixFrameDense

/-! # General point lists in every open neighborhood
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J K : Type*} [Fintype J] [Fintype K] {Z : J → ℂ}

def coordinates (Z : J → ℂ) (i : J × Bool) : ℝ :=
  if i.2 then (Z i.1).im else (Z i.1).re

def digits (Z : J → ℂ) := asComplex (coordinates Z)

structure General (Z : J → ℂ) : Prop where
  inj : Function.Injective (digits Z)
  ind : Indep (univ.image (digits Z))

theorem General.inj_points (g : General Z) : Function.Injective Z := by
  intro i j h
  have e : (i,false) = (j,false) := g.inj (by simp [digits,asComplex,coordinates,h])
  exact congrArg Prod.fst e

theorem General.sublist (g : General Z) (f : K → J) (h : Function.Injective f) :
    General (Z ∘ f) := by
  let v := Prod.map f (id : Bool → Bool)
  have e : digits (Z ∘ f) = digits Z ∘ v := rfl
  constructor
  · rw [e]
    exact g.inj.comp (h.prodMap Function.injective_id)
  apply g.ind.restrict
  rw [e,←image_image]
  exact image_subset_image (subset_univ _)

theorem General.subset (g : General Z) {S : Finset ℂ} (u : S ⊆ univ.image Z) :
    General (fun i : S => i.val) := by
  choose f e using fun i : S => (mem_image.mp (u i.property)).imp
    (fun _ h => h.2)
  have m : Function.Injective f := fun i j h => Subtype.ext
    ((e i).symm.trans ((congrArg Z h).trans (e j)))
  have a : Z ∘ f = (fun i : S => i.val) := funext e
  rw [←a]
  exact g.sublist _ m

theorem general_dense : Dense {Z : J → ℂ | General Z} := by
  apply Metric.dense_iff.mpr
  intro Z r p
  obtain ⟨f,i,h,e⟩ := perturb univ (coordinates Z) (half_pos p)
  let W (j : J) : ℂ := ⟨f (j,false),f (j,true)⟩
  have t : coordinates W = f := by
    funext k
    rcases k with ⟨j,_|_⟩ <;> rfl
  refine ⟨W,?_,show General W from ?_⟩
  · apply (dist_pi_lt_iff p).mpr
    intro j
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have a := e (j,false) (mem_univ _)
    have b := e (j,true) (mem_univ _)
    simp [coordinates,W] at a b ⊢
    linarith
  constructor
  · rw [digits,t]
    exact fun _ _ v => i (mem_univ _) (mem_univ _) v
  rwa [digits,t]

assert_kernel_only General.subset
assert_kernel_only general_dense
end
end TetraStereo.Clar.Six.Frame
