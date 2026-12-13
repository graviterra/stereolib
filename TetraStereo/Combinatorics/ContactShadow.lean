import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Choose
import TetraStereo.KernelOnly

/-! # Binary shadows of rational subspaces

Use every integer point of a rational subspace. A basis of this lattice
spans the rational space after clearing denominators. It remains independent
modulo two because an even vector of the lattice can be halved in the lattice.
Consequently reduction preserves dimension, and subsequent projection cannot
increase either directed dimension loss between two subspaces.
-/

namespace TetraStereo.Combinatorics.ContactShadow

open Module
open scoped Classical
noncomputable section

variable {I J : Type*}

def embed (K : Type) [Field K] : (I → ℤ) →ₗ[ℤ] (I → K) where
  toFun x i := x i
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp [zsmul_eq_mul]

variable (V W : Submodule ℚ (I → ℚ))

def lattice : Submodule ℤ (I → ℤ) :=
  (V.restrictScalars ℤ).comap (embed ℚ)

def reduce : lattice V →ₗ[ℤ] (I → ZMod 2) :=
  (embed (ZMod 2)).domRestrict (lattice V)

/-- The shadow consists exactly of the reductions of integral points. -/
def shadow : Submodule (ZMod 2) (I → ZMod 2) where
  carrier := Set.range (reduce V)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
    exact ⟨z • x,by rw [map_smul,Int.cast_smul_eq_zsmul]⟩

theorem mem_shadow (y : I → ZMod 2) :
    y ∈ shadow V ↔ ∃ x : I → ℤ, embed ℚ x ∈ V ∧ embed (ZMod 2) x = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem monotone : Monotone (shadow (I := I)) := by
  intro A B incl y hy
  obtain ⟨x,hx,rfl⟩ := (mem_shadow A y).mp hy
  exact (mem_shadow B _).mpr ⟨x,incl hx,rfl⟩

theorem inf_le : shadow (V ⊓ W) ≤ shadow V ⊓ shadow W :=
  le_inf (monotone inf_le_left) (monotone inf_le_right)

/-- Saturation at two is the step that can fail for a proper sublattice. -/
theorem halve (x : lattice V) (zero : reduce V x = 0) :
    ∃ y : lattice V, x = (2 : ℤ) • y := by
  have even (i : I) : ∃ z : ℤ, x.val i = 2 * z := by
    have h : (x.val i : ZMod 2) = 0 := congrFun zero i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  choose y hy using even
  have eq : x.val = (2 : ℤ) • y := by funext i; simp [hy]
  have inside : embed ℚ y ∈ V := by
    have mem : embed ℚ x.val ∈ V := x.property
    rw [eq,map_smul,← Int.cast_smul_eq_zsmul ℚ] at mem
    exact (V.smul_mem_iff (by decide : ((2 : ℤ) : ℚ) ≠ 0)).mp mem
  exact ⟨⟨y,inside⟩,Subtype.ext eq⟩

variable {n : ℕ} (b : Basis (Fin n) ℤ (lattice V))

theorem independent : LinearIndependent (ZMod 2) (reduce V ∘ b) := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  choose z hz using fun i => ZMod.intCast_surjective (c i)
  have zero : reduce V (∑ i, z i • b i) = 0 := by
    rw [map_sum]
    simpa only [map_smul,← Int.cast_smul_eq_zsmul (ZMod 2),hz,Function.comp_apply] using h
  obtain ⟨y,eq⟩ := halve V _ zero
  have even : z j = 2 * b.repr y j := by
    have hj := congrArg (fun t => b.repr t j) eq
    simpa only [b.repr_sum_self,map_smul,Finsupp.smul_apply,smul_eq_mul] using hj
  rw [← hz,even,Int.cast_mul,show ((2 : ℤ) : ZMod 2) = 0 by decide,zero_mul]

private theorem image_mem {K : Type} [Field K] (f : lattice V →ₗ[ℤ] (I → K)) (x : lattice V) :
    f x ∈ Submodule.span K (Set.range (f ∘ b)) := by
  rw [← b.sum_repr x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem binary_span :
    Submodule.span (ZMod 2) (Set.range (reduce V ∘ b)) = shadow V := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact image_mem V b _ x

variable [Fintype I]

private theorem clear (q : I → ℚ) :
    ∃ x : I → ℤ, ∃ m : ℚ, m ≠ 0 ∧ embed ℚ x = m • q := by
  let d := ∏ i, (q i).den
  have nz : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz)
  have divides (i : I) : ∃ k, d = (q i).den * k :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose k hk using divides
  refine ⟨fun i => (q i).num * (k i : ℤ),d,Nat.cast_ne_zero.mpr nz,?_⟩
  funext i
  change (((q i).num * (k i : ℤ) : ℤ) : ℚ) = d * q i
  rw [mul_comm (d : ℚ),hk i,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]

private theorem rational_span :
    Submodule.span ℚ (Set.range ((embed ℚ).domRestrict (lattice V) ∘ b)) = V := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (b i).property
  · intro x hx
    obtain ⟨z,m,nz,eq⟩ := clear x
    have inside : embed ℚ z ∈ V := eq.symm ▸ V.smul_mem m hx
    apply (Submodule.smul_mem_iff _ nz).mp
    rw [← eq]
    exact image_mem V b _ ⟨z,inside⟩

theorem dimension : finrank (ZMod 2) (shadow V) = finrank ℚ V := by
  obtain ⟨n,a⟩ := Submodule.basisOfPid (Pi.basisFun ℤ I) (lattice V)
  have inj : Function.Injective ((embed ℚ).domRestrict (lattice V)) := by
    intro x y eq
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun eq i)
  have ind := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (a.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr inj))
  have rat := finrank_span_eq_card ind
  rw [rational_span V a] at rat
  rw [← binary_span V a,finrank_span_eq_card (independent V a),rat]

/-- An integral normal to the rational space gives a binary parity check
on its entire shadow, including points outside any chosen generating list. -/
theorem normal (a : I → ℤ) (h : ∀ x ∈ V, ∑ i, (a i : ℚ) * x i = 0)
    {y : I → ZMod 2} (hy : y ∈ shadow V) : ∑ i, (a i : ZMod 2) * y i = 0 := by
  obtain ⟨x,hx,rfl⟩ := (mem_shadow V y).mp hy
  have z : ∑ i, a i * x i = 0 := by
    rw [← Int.cast_eq_zero (α := ℚ),Int.cast_sum]
    simp only [Int.cast_mul]
    exact h _ hx
  change ∑ i, (a i : ZMod 2) * (x i : ZMod 2) = 0
  rw [← Int.cast_zero (R := ZMod 2),← z,Int.cast_sum]
  simp only [Int.cast_mul]

variable (P : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2))

/-- Pull a proposed output check back through the projection. -/
theorem projected_normal [Fintype J] (a : I → ℤ) (c : J → ZMod 2)
    (pull : ∀ y, ∑ j, c j * P y j = ∑ i, (a i : ZMod 2) * y i)
    (h : ∀ x ∈ V, ∑ i, (a i : ℚ) * x i = 0)
    {z : J → ZMod 2} (hz : z ∈ (shadow V).map P) : ∑ j, c j * z j = 0 := by
  obtain ⟨y,hy,rfl⟩ := hz
  exact (pull y).trans (normal V a h hy)

private theorem nullity {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y]
    (F : (I → ZMod 2) →ₗ[ZMod 2] Y) (A : Submodule (ZMod 2) (I → ZMod 2)) :
    finrank (ZMod 2) (A.map F) + finrank (ZMod 2) ↥(A ⊓ LinearMap.ker F) =
      finrank (ZMod 2) A := by
  have h := (F.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq A,Submodule.map_comap_subtype] at h
  exact h

def loss {K X : Type*} [Field K] [AddCommGroup X] [Module K X] (A B : Submodule K X) :=
  finrank K A - finrank K ↥(A ⊓ B)

/-- The dimension in one subspace lost on intersection with the other
cannot increase under reduction followed by any binary linear map. -/
theorem directed :
    loss ((shadow V).map P) ((shadow W).map P) ≤ loss V W := by
  have inside : (shadow (V ⊓ W)).map P ≤ (shadow V).map P ⊓ (shadow W).map P :=
    (Submodule.map_mono (inf_le V W)).trans (Submodule.map_inf_le P)
  have kernels : shadow (V ⊓ W) ⊓ LinearMap.ker P ≤ shadow V ⊓ LinearMap.ker P :=
    inf_le_inf (monotone inf_le_left) le_rfl
  have r := Submodule.finrank_mono inside
  have s := Submodule.finrank_mono kernels
  have a := nullity P (shadow V)
  have b := nullity P (shadow (V ⊓ W))
  rw [dimension] at a b
  unfold loss
  omega

/-- The standard subspace distance is the sum of the two directed losses. -/
theorem nonexpansive :
    loss ((shadow V).map P) ((shadow W).map P) +
      loss ((shadow W).map P) ((shadow V).map P) ≤ loss V W + loss W V :=
  Nat.add_le_add (directed V W P) (directed W V P)

variable [Fintype J] (M : Submodule ℤ (lattice V)) (C : Submodule (ZMod 2) (J → ZMod 2))

/-- If a subgroup of integer witnesses reads inside the code, the
quotient maps onto the projected shadow modulo the code. The index
is expressed as a natural cardinal, zero for an infinite quotient. -/
theorem index_loss (inside : ∀ x ∈ M, P (reduce V x) ∈ C) :
    2 ^ loss ((shadow V).map P) C ∣ Nat.card (lattice V ⧸ M) := by
  let A := (shadow V).map P
  let B := A.map C.mkQ
  let F := (C.mkQ.comp P).restrictScalars ℤ
  let f : lattice V →ₗ[ℤ] B := (F.comp (reduce V)).codRestrict (B.restrictScalars ℤ)
    (fun x => ⟨P (reduce V x),⟨reduce V x,⟨x,rfl⟩,rfl⟩,rfl⟩)
  have kill : M ≤ LinearMap.ker f := by
    intro x hx
    exact LinearMap.mem_ker.mpr (Subtype.ext ((Submodule.Quotient.mk_eq_zero C).mpr (inside x hx)))
  have onto : Function.Surjective (M.liftQ f kill) := by
    intro y
    obtain ⟨z,⟨w,⟨x,rfl⟩,rfl⟩,hz⟩ := y.property
    exact ⟨M.mkQ x,Subtype.ext hz⟩
  have dvd := AddSubgroup.card_dvd_of_surjective (M.liftQ f kill).toAddMonoidHom onto
  have eq : loss A C = finrank (ZMod 2) B := by
    have h := nullity C.mkQ A
    rw [Submodule.ker_mkQ] at h
    exact Nat.sub_eq_of_eq_add h.symm
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,← eq] at dvd
  exact dvd

/-- In particular each dimension of excess over the code dimension
forces a factor of two in the finite index. -/
theorem index_bound (inside : ∀ x ∈ M, P (reduce V x) ∈ C) :
    2 ^ (finrank (ZMod 2) ((shadow V).map P) - finrank (ZMod 2) C) ∣
      Nat.card (lattice V ⧸ M) := by
  apply dvd_trans _ (index_loss V P M C inside)
  exact pow_dvd_pow 2 (Nat.sub_le_sub_left (Submodule.finrank_mono inf_le_right) _)

assert_kernel_only TetraStereo.Combinatorics.ContactShadow.mem_shadow
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.monotone
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.inf_le
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.halve
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.independent
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.dimension
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.normal
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.projected_normal
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.directed
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.nonexpansive
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.index_loss
assert_kernel_only TetraStereo.Combinatorics.ContactShadow.index_bound

end
end TetraStereo.Combinatorics.ContactShadow
