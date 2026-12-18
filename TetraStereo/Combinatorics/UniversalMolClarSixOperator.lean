import TetraStereo.Combinatorics.UniversalMolClarSixImage

/-! # Marginalizing a mixed setting with a spectator character

The local factor two at each X site compensates for summing the
unused bit twice in the full spin space. After summation the
unnormalized X projector at each such site is I + X.
-/
namespace TetraStereo.Clar.Six
open Finset Inertia Letter Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [DecidableEq J]

def labels (U T : Finset J) : Quantum.Word J :=
  fun i => if i ∈ U then X else if i ∈ T then Z else one

def bundle (U V T : Finset J) (i : J) :=
  if i ∈ U then pauli one + pauli X else pauli (labels V T i)

def location (U : Finset J) (i : J) (b : Bool) : ℂ :=
  if i ∈ U then 0 else if b then 1 else -1

def choice (U : Finset J) (z : Spin J) (i : J) := location U i (z i)

def siteSign (T : Finset J) (i : J) (b : Bool) := if i ∈ T then polarity b else 1

def siteWeight (U : Finset J) (i : J) : ℂ := if i ∈ U then 2 else 1

theorem local_sum {U T : Finset J} (h : Disjoint U T) (i : J) (x y : Bool) :
    (∑ b, siteWeight U i * (siteSign T i b * proj (location U i b) x y)) =
      bundle U ∅ T i x y := by
  by_cases u : i ∈ U
  · have t := disjoint_left.mp h u
    cases x <;> cases y <;>
      norm_num [siteWeight,siteSign,proj,location,slot,map_ofNat,bundle,u,t,pauli,entry,eye]
  by_cases t : i ∈ T <;> cases x <;> cases y <;>
    norm_num [siteWeight,siteSign,proj,location,slot,map_ofNat,bundle,u,t,pauli,entry,eye,labels,sign,polarity]

variable [Fintype J]

theorem char_prod {T : List J} (nd : T.Nodup) (z : Spin J) :
    (∏ i, siteSign T.toFinset i (z i)) = character T z := by
  have e : univ.filter (fun i => i ∈ T.toFinset) = T.toFinset := by ext; simp
  rw [character,← List.prod_toFinset _ nd,←e,prod_filter]
  simp [siteSign]

theorem weight_prod (U : Finset J) :
    (∏ i, siteWeight U i) = (2 : ℂ)^U.card := by
  have e : univ.filter (fun i => i ∈ U) = U := by ext; simp
  unfold siteWeight
  rw [←prod_filter,e,prod_const]

theorem weighted {U : Finset J} {T : List J} (nd : T.Nodup) (h : Disjoint U T.toFinset) :
    scaled (2^U.card) (∑ z, scaled (character T z) (tens (proj ∘ choice U z))) =
      tens (bundle U ∅ T.toFinset) := by
  funext x y
  let f (i : J) (b : Bool) :=
    siteWeight U i * (siteSign T.toFinset i b * proj (location U i b) (x i) (y i))
  have at_site (i : J) : bundle U ∅ T.toFinset i (x i) (y i) = ∑ b, f i b :=
    (local_sum h i (x i) (y i)).symm
  conv_rhs =>
    rw [tens]
    simp only [at_site]
    rw [Fintype.prod_sum]
  simp only [scaled,sum_apply,mul_sum,tens,Function.comp_apply,choice,f,prod_mul_distrib,
    weight_prod,char_prod nd]

assert_kernel_only local_sum
assert_kernel_only weighted
end
end TetraStereo.Clar.Six
