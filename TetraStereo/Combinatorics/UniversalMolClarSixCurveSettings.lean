import TetraStereo.Combinatorics.UniversalMolClarSixCurveSlice

/-! # A finite description of the product curve with integral parameters
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Function
variable {J : Type*} {i : J} {L : List J}

structure Dial where
  knots : Finset ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  first : 0 < r
  scale : 0 < t

def Dial.local (a : Dial) (z : ℂ) : Pair :=
  ((a.t : ℂ) * (D a.knots).eval z) • pair a.r a.s + (1 : ℂ) • pair 0 1

theorem Dial.real (a : Dial) (x : ℝ) (b : Bool) :
    conj (a.local x b) = a.local x b := by
  cases b <;> simp [Dial.local,pair,real_root]

theorem Dial.live (a : Dial) {z : ℂ} (h : z.re < 0) : a.local z false ≠ 0 := by
  have r : a.r ≠ 0 := a.first.ne'
  have t : a.t ≠ 0 := a.scale.ne'
  simp [Dial.local,pair,left_half _ h,r,t]

def settings (R : J → Dial) (z : ℂ) : Rows J := fun i => (R i).local z

def cost (L : List J) (R : J → Dial) := (L.map fun j => (R j).knots.card).sum

theorem cost_step (n : i ∉ L) (a : Dial) (R : J → Dial) :
    cost (i::L) (update R i a) = a.knots.card + cost L R := by
  simp only [cost,List.map_cons,List.sum_cons,update_self]
  congr 2
  apply List.map_congr_left
  intro j m
  rw [update_of_ne (show j ≠ i from fun e => n (e ▸ m))]

theorem eval_step {f : Family J} (h : Multi (i::L) f) (a : Dial) (R : J → Dial) (z : ℂ) :
    f (settings (update R i a) z) =
      (a.t : ℂ) * (D a.knots).eval z * slice i (pair a.r a.s) f (settings R z) +
      slice i (pair 0 1) f (settings R z) := by
  have e : settings (update R i a) z = update (settings R z) i (a.local z) := by
    funext j
    by_cases b : j = i
    · subst j; simp [settings]
    simp [settings,b]
  rw [e,Dial.local,h.linear i (.head _),one_mul]
  rfl

assert_kernel_only Dial.live
assert_kernel_only eval_step
end
end TetraStereo.Clar.Six.Curve
