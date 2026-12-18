import TetraStereo.Combinatorics.UniversalMolClarPhysicalRepresentation

/-! # A laboratory edge test with all four signs

Use X at right site i and left site j. The two outcome bits
x,y refer to that order, with false denoting the positive result.
All spectators have computational bit one on the left and zero
on the right. An occupied edge admits only opposite X results.
-/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I]

def edgeAxes (i j : I) : Bits I :=
  Sum.elim (fun a => decide (a = j)) (fun a => decide (a = i))

def edgeBits (i j : I) (x y : Bool) : Bits I :=
  Sum.elim (fun a => if a = j then y else true) (fun a => if a = i then x else false)

def edgeRow (i j : I) (x y : Bool) : Row (Sites I) :=
  Sum.elim
    (fun a b => if a = j then if !b && !y then -Dimer.d else Dimer.d else if b then 1 else 0)
    (fun a b => if a = i then if !b && x then -Dimer.d else Dimer.d else if b then 1 else 0)

theorem edge_projector (i j : I) (x y : Bool) (s : Sites I) :
    projector (lab (edgeRow i j x y) s) =
    projector (setting (edgeAxes i j) (edgeBits i j x y) s) := by
  funext u v
  cases s with
  | inl a =>
    by_cases e : a = j <;> cases u <;> cases v <;> cases y <;>
      simp [projector,lab,edgeRow,setting,edgeAxes,edgeBits,bra,e]
  | inr a =>
    by_cases e : a = i <;> cases u <;> cases v <;> cases x <;>
      simp [projector,lab,edgeRow,setting,edgeAxes,edgeBits,bra,e]

variable [Fintype I]

def edgeTest (i j : I) (x y : Bool) :=
  effect (setting (edgeAxes i j) (edgeBits i j x y))

theorem edge_effect (i j : I) (x y : Bool) :
    edgeTest i j x y = effect (lab (edgeRow i j x y)) := by
  rw [edgeTest,effect_tens,effect_tens]
  exact congrArg tens (funext fun s => (edge_projector i j x y s).symm)

theorem edge_flips (i j : I) : flips (edgeAxes i j) = 2 := by
  have e : (univ.filter fun k => edgeAxes i j k = true) =
      ({Sum.inl j,Sum.inr i} : Finset (Sites I)) := by
    ext k
    cases k <;> simp [edgeAxes]
  rw [flips,e]
  simp

def edgeValue (i j : I) (x y : Bool) (P : Perm I) : ℂ :=
  if P i = j then if x = y then 0 else 1 else 1/2

theorem edge_amplitude (i j : I) (x y : Bool) (P : Perm I) :
    Product.amplitude (edgeRow i j x y) P = edgeValue i j x y P := by
  let W := edgeRow i j x y
  let f := fun t => ∑ b, W (.inr t) b * W (.inl (P t)) b
  have other (t : I) (u : t ≠ i) (v : t ≠ P.symm j) : f t = 1 := by
    have n : P t ≠ j := fun e => v (P.eq_symm_apply.mpr e)
    simp [f,W,edgeRow,u,n]
  change ∏ t, f t = _
  rw [←mul_prod_erase _ _ (mem_univ i),edgeValue]
  split
  next e =>
    have g : P.symm j = i := (P.eq_symm_apply.mpr e).symm
    rw [prod_eq_one (fun t h => other t (mem_erase.mp h).1 (g ▸ (mem_erase.mp h).1)),mul_one]
    cases x <;> cases y <;> norm_num [f,W,edgeRow,e,Dimer.d_sq]
  next ne =>
    have g : P.symm j ≠ i := fun e => ne (P.eq_symm_apply.mp e.symm)
    have u : P.symm j ∈ univ.erase i := mem_erase.mpr ⟨g,mem_univ _⟩
    have v : f i = Dimer.d := by simp [f,W,edgeRow,ne]
    have b : f (P.symm j) = Dimer.d := by simp [f,W,edgeRow,g]
    rw [←mul_prod_erase _ _ u,prod_eq_one (fun t h =>
      other t (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1),v,b,mul_one,Dimer.d_sq]
    norm_num

assert_kernel_only edge_effect
assert_kernel_only edge_flips
assert_kernel_only edge_amplitude
end
end TetraStereo.Clar.Physical
