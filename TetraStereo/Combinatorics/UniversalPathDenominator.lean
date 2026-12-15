import TetraStereo.KernelOnly
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Denominator obstructions for ordered cycle products

A bit selects either its gain or the identity. The gains can be
noncommuting, and the same label can occur more than once. Isolating
one selected occurrence costs at most the denominators of all the
other factors times the denominator of the observed product.

Applying this once to an identity product and once to a collision
gives two distinct tests. The former rules out nontrivial closure.
The latter separates all products, including nonidentity ones.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Denominator

variable {I G : Type} [Group G]

structure Law (d : G → ℕ) : Prop where
  one : d 1 = 1
  inv : ∀ x, d x⁻¹ = d x
  mul : ∀ x y, d (x*y) ∣ d x * d y

def weight (a : I → ℕ) (L : List I) : ℕ := (L.map a).prod

def word (F : I → G) (L : List I) (u : I → Bool) : G :=
  (L.map fun i => if u i then F i else 1).prod

variable {d : G → ℕ} {F : I → G} {L : List I} {i : I} {u v : I → Bool}

theorem factor (h : Law d) (x y : G) : d x ∣ d (x*y) * d y := by
  simpa only [mul_inv_cancel_right,h.inv] using h.mul (x*y) y⁻¹

theorem rest (h : Law d) (x y : G) : d y ∣ d (x*y) * d x := by
  rw [mul_comm]
  simpa only [inv_mul_cancel_left,h.inv] using h.mul x⁻¹ (x*y)

theorem divides (h : Law d) (F : I → G) (L : List I) (u : I → Bool) :
    d (word F L u) ∣ weight (d ∘ F) L := by
  induction L with
  | nil => simp [word,weight,h.one]
  | cons j L ih =>
    let x := if u j then F j else 1
    have hx : d x ∣ d (F j) := by
      unfold x
      split
      · exact dvd_refl _
      simp [h.one]
    exact dvd_trans (h.mul x (word F L u)) (Nat.mul_dvd_mul hx ih)

variable [DecidableEq I]

theorem omit_off (off : u i = false) (F : I → G) (L : List I) :
    word F L u = word F (L.erase i) u := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    by_cases e : j = i
    · subst j
      simp [word,off]
    rw [List.erase_cons_tail (by simpa using e)]
    exact congrArg (fun z => (if u j then F j else 1) * z) ih

/-- Isolate one occurrence while preserving the order of every other gain. -/
theorem isolate (h : Law d) (F : I → G) (mem : i ∈ L) (on : u i = true) :
    d (F i) ∣ d (word F L u) * weight (d ∘ F) (L.erase i) := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    by_cases e : j = i
    · subst j
      rw [List.erase_cons_head]
      have head : word F (i::L) u = F i * word F L u := by simp [word,on]
      rw [head]
      exact dvd_trans (factor h _ _) (Nat.mul_dvd_mul (dvd_refl _) (divides h F L u))
    rw [List.erase_cons_tail (by simpa using e)]
    let x := if u j then F j else 1
    have hx : d x ∣ d (F j) := by
      unfold x
      split
      · exact dvd_refl _
      simp [h.one]
    have tail := dvd_trans (rest h x (word F L u)) (Nat.mul_dvd_mul (dvd_refl _) hx)
    change d (F i) ∣ d (x * word F L u) * (d (F j) * weight (d ∘ F) (L.erase i))
    rw [← mul_assoc]
    exact dvd_trans (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e)))
      (Nat.mul_dvd_mul tail (dvd_refl _))

theorem closure (h : Law d) (mem : i ∈ L) (on : u i = true) (closed : word F L u = 1) :
    d (F i) ∣ weight (d ∘ F) (L.erase i) := by
  simpa only [closed,h.one,one_mul] using isolate h F mem on

private theorem one_sided (h : Law d) (mem : i ∈ L) (on : u i = true) (off : v i = false)
    (eq : word F L u = word F L v) :
    d (F i) ∣ weight (d ∘ F) (L.erase i) ^ 2 := by
  have b := isolate h F mem on
  rw [eq,omit_off off] at b
  rw [pow_two]
  exact dvd_trans b (Nat.mul_dvd_mul (divides h F _ v) (dvd_refl _))

theorem collision (h : Law d) (mem : i ∈ L) (ne : u i ≠ v i) (eq : word F L u = word F L v) :
    d (F i) ∣ weight (d ∘ F) (L.erase i) ^ 2 := by
  cases hu : u i <;> cases hv : v i
  · exact (ne (hu.trans hv.symm)).elim
  · exact one_sided h mem hv hu eq.symm
  · exact one_sided h mem hu hv eq
  exact (ne (hu.trans hv.symm)).elim

def Excludes (a : I → ℕ) (L : List I) :=
  ∀ i ∈ L, ¬ a i ∣ weight a (L.erase i)

def Separates (a : I → ℕ) (L : List I) :=
  ∀ i ∈ L, ¬ a i ∣ weight a (L.erase i) ^ 2

theorem closure_iff (h : Law d) (test : Excludes (d ∘ F) L) :
    word F L u = 1 ↔ ∀ i ∈ L, u i = false := by
  constructor
  · intro closed i mem
    cases hu : u i
    · rfl
    exact (test i mem (closure h mem hu closed)).elim
  intro off
  clear test
  induction L with
  | nil => rfl
  | cons j L ih =>
    have t := ih (fun i mem => off i (List.mem_cons_of_mem _ mem))
    simp only [word,List.map_cons,List.prod_cons,off j List.mem_cons_self] at t ⊢
    simpa using t

theorem agree (h : Law d) (test : Separates (d ∘ F) L) (eq : word F L u = word F L v) :
    ∀ i ∈ L, u i = v i := by
  intro i mem
  by_contra ne
  exact test i mem (collision h mem ne eq)

theorem injective (h : Law d) (test : Separates (d ∘ F) L) (cover : ∀ i, i ∈ L) :
    Function.Injective (word F L) :=
  fun _ _ eq => funext fun i => agree h test eq i (cover i)

theorem product_count [Finite I] (h : Law d) (test : Separates (d ∘ F) L)
    (cover : ∀ i, i ∈ L) :
    Nat.card (Set.range (word F L)) = 2 ^ Nat.card I := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (injective h test cover)),Nat.card_fun]
  simp

assert_kernel_only divides
assert_kernel_only isolate
assert_kernel_only closure
assert_kernel_only collision
assert_kernel_only closure_iff
assert_kernel_only agree
assert_kernel_only injective
assert_kernel_only product_count
end TetraStereo.Combinatorics.UniversalStereo.Path.Denominator
