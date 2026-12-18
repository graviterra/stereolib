import TetraStereo.Combinatorics.UniversalMolClarStripConnectivity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # An Euler bound from the discrete integral

Record the vertex sums of a weighting, omitting one redundant
sum, and the integrals on the cells inside the change. These
data determine the weighting on its closed region, over the
integers. Comparing free module ranks gives the Euler inequality
without choosing an embedding in a topological plane.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual Module
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)} {w : Point}

def primitive (a : Chart E) (w : Point) (v : Edge E → ℤ) (f : Face B) :=
  f.elim 0 (fun p => height a v p - height a v w)

theorem derivative (G : Solid a B) (hw : w ∉ B) {v : Edge E → ℤ} (h : Regular v 0)
    (e : Edge E) : drop (net a B) (primitive a w v) e = v e := by
  have constant := G.exterior (height a v) fun r l n s t =>
    sub_eq_zero.mp ((increments a h n).trans (absent G _ n s t))
  have read (p : Point) : primitive a w v (face B p) = height a v p - height a v w := by
    by_cases hp : p ∈ B
    · simp [face,primitive,hp]
    · simp [face,primitive,hp,constant p w hp hw]
  simp only [drop,net,read,sub_sub_sub_cancel_right]
  rw [increments a h (a.near (R e) (L e) e.property),edge_value]

def extend (A : Finset (Edge E)) : (A → ℤ) →ₗ[ℤ] (Edge E → ℤ) where
  toFun x e := if h : e ∈ A then x ⟨e,h⟩ else 0
  map_add' x y := by funext e;split <;> simp_all
  map_smul' k x := by funext e;split <;> simp_all

omit [Fintype I] in
@[simp] theorem extend_get {A : Finset (Edge E)} (x : A → ℤ) (e : A) :
    extend A x e = x e := dif_pos e.property

omit [Fintype I] in
theorem extend_support {A : Finset (Edge E)} (x : A → ℤ) {e} (h : e ∉ A) :
    extend A x e = 0 := dif_neg h

def lines (s : Edge E → I) (Y : Finset I) : (Edge E → ℤ) →ₗ[ℤ] (Y → ℤ) where
  toFun x i := line s x i
  map_add' x y := by
    funext i
    simp only [line,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  map_smul' k x := by
    funext i
    simp only [line,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by split <;> simp

def integrals (a : Chart E) (w : Point) (S : Finset (Face B)) :
    (Edge E → ℤ) →ₗ[ℤ] (S → ℤ) where
  toFun x f := primitive a w x f.val
  map_add' x y := by
    funext f
    have h (p) : height a (x+y) p = height a x p + height a y p := by
      rw [height,height,height,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by split <;> simp
    cases f with
    | mk t _ => cases t <;> simp [primitive,h]; ring
  map_smul' k x := by
    funext f
    have h (p) : height a (k • x) p = k * height a x p := by
      rw [height,height,mul_sum]
      exact sum_congr rfl fun _ _ => by split <;> simp
    cases f with
    | mk t _ => cases t <;> simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,primitive,Option.elim_none,Option.elim_some,h,mul_sub,mul_zero]

theorem field_zero {A : Finset (Edge E)} {s : Edge E → I}
    {Y : Finset I} (hy : ∀ e ∈ A, s e ∈ Y) {x : A → ℤ}
    (h : lines s Y (extend A x) = 0) (i : I) : line s (extend A x) i = 0 := by
  by_cases m : i ∈ Y
  · exact congrFun h ⟨i,m⟩
  apply sum_eq_zero
  intro e _
  split
  · next he => exact extend_support _ (fun v => m (he ▸ hy _ v))
  rfl

theorem from_vanish {z : Edge E → ℤ} (k : I)
    (rows : ∀ i, line R z i = 0) (cols : ∀ j, j ≠ k → line L z j = 0) :
    Regular z 0 := by
  refine ⟨rows,fun j => ?_⟩
  by_cases m : j = k
  · subst j
    have sum (s : Edge E → I) : ∑ i, line s z i = ∑ e, z e := by
      simp only [line];rw [sum_comm];simp
    rw [← sum_eq_single_of_mem k (mem_univ _) (fun j _ ne => cols j ne),sum,← sum R]
    exact sum_eq_zero (fun i _ => rows i)
  exact cols _ m

theorem linear_bound (G : Solid a B) (H : Region a P Q S) (A : Finset (Edge E))
    (U V : Finset I) {k : I} (hk : k ∈ V)
    (right : ∀ e ∈ A, R e ∈ U) (left : ∀ e ∈ A, L e ∈ V)
    (touch : ∀ e ∈ A, Touching (net a B) S e) :
    A.card + 1 ≤ U.card + V.card + S.card := by
  obtain ⟨w,hw⟩ := outside B
  let f := ((lines (E := E) R U).prod ((lines (E := E) L (V.erase k)).prod
    (integrals a w S))).comp (extend A)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h : (lines R U (extend A x),lines L (V.erase k) (extend A x),
        integrals a w S (extend A x)) = (0,0,0) := hx
    simp only [Prod.mk.injEq] at h
    have col (j) (nj : j ≠ k) : line L (extend A x) j = 0 := by
      by_cases m : j ∈ V
      · exact congrFun h.2.1 ⟨j,mem_erase.mpr ⟨nj,m⟩⟩
      apply sum_eq_zero
      intro e _
      split
      · next he => exact extend_support _ (fun v => m (he ▸ left _ v))
      rfl
    have reg := from_vanish k (field_zero right h.1) col
    let u := primitive (B := B) a w (extend A x)
    have eq (e) (t : ¬Touching (net a B) S e) : u ((net a B).s e) = u ((net a B).t e) :=
      sub_eq_zero.mp ((derivative G hw reg e).trans (extend_support _ (fun h => t (touch _ h))))
    have zero (g) : u g = 0 := by
      by_cases mg : g ∈ S
      · exact congrFun h.2.2 ⟨g,mg⟩
      exact H.exterior G u eq mg
    funext e
    rw [← extend_get x e,← derivative G hw reg]
    exact sub_eq_zero.mpr ((zero _).trans (zero _).symm)
  have n := LinearMap.finrank_le_finrank_of_injective inj
  simp only [finrank_prod,finrank_pi,Fintype.card_coe] at n
  have := card_erase_add_one hk
  omega

assert_kernel_only linear_bound
end
end TetraStereo.Clar.Hex.Strip
