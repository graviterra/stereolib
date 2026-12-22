import TetraStereo.Gaussian.PrimaryKernels
import TetraStereo.Gaussian.PrimaryAgreement
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Graviterra — a fixed operator with variable local primary support

On the product of one-dimensional chambers the distinguished labels
are stable under splitting off any nonzero coordinate. A local rank
observes just one chamber. It is a normalized rank on the global carrier
and need not be strict. A diagonal operator with distinct eigenvalues
has exactly one finite type in each chamber, and different chambers
have disjoint support. Two chambers give a central projection.
-/

noncomputable section
namespace Graviterra.Primary.Chambers
open Polynomial LinearMap
variable {K I : Type*} [Field K] [DecidableEq I]

def diagonal (u : I → K) : Module.End K (I → K) :=
  LinearMap.pi fun i => u i • LinearMap.proj i

omit [DecidableEq I] in
theorem diagonal_apply (u x : I → K) (i : I) : diagonal u x i = u i * x i := rfl

omit [DecidableEq I] in
theorem action (u : I → K) (p : K[X]) (x : I → K) (i : I) :
    aeval (diagonal u) p x i = p.eval (u i) * x i := by
  have powers (n : ℕ) : ((diagonal u)^n) x i = u i ^ n * x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,diagonal_apply,ih,pow_succ',mul_assoc]
  rw [aeval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,powers,mul_assoc]

def point (K : Type*) [Field K] (i : I) : I → K := Pi.single i 1

theorem point_ne (i : I) : point K i ≠ 0 := by
  intro h
  have t := congrFun h i
  simp [point] at t

def split (S : Submodule K (I → K)) : Prop :=
  ∀ i x, x ∈ S → x i ≠ 0 → point K i ∈ S

open Classical in
def val (i : I) (S : Submodule K (I → K)) : ℝ := if point K i ∈ S then 1 else 0

variable {S L : Submodule K (I → K)}

theorem pieces (hs : split S) (hl : split L) (i : I) (x : I → K)
    (mem : x ∈ S ⊔ L) (nz : x i ≠ 0) : point K i ∈ S ∨ point K i ∈ L := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp mem
  by_cases e : y i = 0
  · exact Or.inr (hl i z hz (by simpa [e] using nz))
  exact Or.inl (hs i y hy e)

theorem split_sup (hs : split S) (hl : split L) : split (S ⊔ L) := by
  intro i x hx nz
  exact (pieces hs hl i x hx nz).elim
    (fun h => (le_sup_left : S ≤ S ⊔ L) h) (fun h => (le_sup_right : L ≤ S ⊔ L) h)

theorem modular (hs : split S) (hl : split L) (i : I) :
    val i (S ⊔ L) + val i (S ⊓ L) = val i S + val i L := by
  classical
  have w : point K i ∈ S ⊔ L ↔ point K i ∈ S ∨ point K i ∈ L :=
    ⟨fun h => pieces hs hl i _ h (by simp [point]),fun t => t.elim
      (fun h => (le_sup_left : S ≤ S ⊔ L) h) (fun h => (le_sup_right : L ≤ S ⊔ L) h)⟩
  by_cases s : point K i ∈ S <;> by_cases l : point K i ∈ L <;>
    simp [val,w,s,l]

variable (u : I → K) (p : K[X])

theorem on_point (i : I) :
    aeval (diagonal u) p (point K i) = p.eval (u i) • point K i := by
  funext j
  rw [action,Pi.smul_apply,smul_eq_mul]
  by_cases e : j = i
  · rw [e]
  simp [point,e]

theorem point_kernel (i : I) :
    point K i ∈ ker (aeval (diagonal u) p) ↔ p.eval (u i) = 0 := by
  rw [mem_ker,on_point,smul_eq_zero,or_iff_left (point_ne _)]

theorem ker_split : split (ker (aeval (diagonal u) p)) := by
  intro i x hx nz
  have e := congrFun (mem_ker.mp hx) i
  rw [action,Pi.zero_apply] at e
  exact (point_kernel u p i).mpr ((mul_eq_zero.mp e).resolve_right nz)

theorem image_parts (hs : split S) (i : I) (x : I → K)
    (hx : x ∈ S.map (aeval (diagonal u) p)) (nz : x i ≠ 0) :
    point K i ∈ S ∧ p.eval (u i) ≠ 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [action] at nz
  exact ⟨hs i y hy (right_ne_zero_of_mul nz),left_ne_zero_of_mul nz⟩

theorem into_image (i : I) (hs : point K i ∈ S) (ne : p.eval (u i) ≠ 0) :
    point K i ∈ S.map (aeval (diagonal u) p) := by
  refine ⟨(p.eval (u i))⁻¹ • point K i,S.smul_mem _ hs,?_⟩
  rw [map_smul,on_point,inv_smul_smul₀ ne]

theorem image_split (hs : split S) : split (S.map (aeval (diagonal u) p)) := by
  intro i x hx nz
  obtain ⟨a,b⟩ := image_parts u p hs i x hx nz
  exact into_image u p i a b

theorem nullity (hs : split S) (i : I) :
    val i S = val i (S ⊓ ker (aeval (diagonal u) p)) + val i (S.map (aeval (diagonal u) p)) := by
  classical
  have e : point K i ∈ S.map (aeval (diagonal u) p) ↔ point K i ∈ S ∧ p.eval (u i) ≠ 0 :=
    ⟨fun h => image_parts u p hs i _ h (by simp [point]),fun h => into_image u p i h.1 h.2⟩
  simp only [val,Submodule.mem_inf,e,point_kernel]
  by_cases s : point K i ∈ S <;> by_cases z : p.eval (u i) = 0 <;> simp [s,z]

def localRank (i : I) : Ranked (diagonal u) where
  ok := split
  r := val i
  mono := by
    intro X Y h
    by_cases hx : point K i ∈ X
    · simp [val,hx,h hx]
    by_cases hy : point K i ∈ Y <;> simp [val,hx,hy]
  bot := by simp [val,point_ne]
  top := by simp [val]
  sup := split_sup
  modular := fun hs hl => modular hs hl i
  kernel p := ker_split u p
  image p := image_split u p
  nullity p _ h := nullity u p h i

open Classical in
theorem local_kernel (i : I) (n : ℕ) :
    ((localRank u i).profile p).w n = if p.eval (u i)^n = 0 then 1 else 0 := by
  classical
  change val i (ker ((aeval (diagonal u) p)^n)) = _
  rw [← map_pow]
  simp only [val,point_kernel,eval_pow]

def roots (u : I → K) (i : I) := X - C (u i)

omit [DecidableEq I] in
theorem distinct (inj : Function.Injective u) :
    Pairwise fun i j => IsCoprime (roots u i) (roots u j) :=
  fun _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (inj.ne h)).isUnit

theorem local_law (inj : Function.Injective u) (i : I) :
    (localRank u i).law (roots u) (distinct u inj) = Law.companion i 0 := by
  apply Law.ext_w
  intro j k
  rw [Law.companion_eq]
  change ((localRank u i).profile (roots u j)).w k = _
  rw [local_kernel]
  cases k with
  | zero => simp [share]
  | succ n =>
    by_cases h : j = i
    · subst j
      simp [roots,share]
    have e := sub_ne_zero.mpr (inj.ne (Ne.symm h))
    simp [roots,h,pow_ne_zero _ e]

end Graviterra.Primary.Chambers

#print axioms Graviterra.Primary.Chambers.nullity
#print axioms Graviterra.Primary.Chambers.local_law
