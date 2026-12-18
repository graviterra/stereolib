import TetraStereo.Combinatorics.UniversalMolClarSixCurveSettings

/-! # Degree accounting for restrictions of arbitrary multilinear functions
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Function
variable {J V : Type*} {L : List J} {R : J → Dial} {f : Family J} {n : ℕ}

def restrict (R : J → Dial) : Family J →ₗ[ℂ] ℂ → ℂ where
  toFun g := fun z => g (settings R z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_at (R : J → Dial) (f : Family J) (z : ℂ) : restrict R f z = f (settings R z) := rfl

theorem low_cost (d : L.Nodup) (h : Multi L f) (R : J → Dial) :
    Low (restrict R f) (cost L R + 1) := by
  induction L generalizing f with
  | nil =>
    have e : restrict R f = (fun _ => f (settings R 0)) := by
      funext z
      exact h.depends _ _ (by simp)
    rw [e]
    exact Low.constant _ _ (Nat.succ_pos _)
  | cons i L ih =>
    obtain ⟨m,b⟩ := List.nodup_cons.mp d
    let a := R i
    have l := ih b (h.drop m (pair a.r a.s))
    have r := ih b (h.drop m (pair 0 1))
    have u := l.extend r (le_refl a.knots.card) a.t
    have s : update R i a = R := update_eq_self i R
    have k : cost (i::L) R + 1 = cost L R + 1 + a.knots.card := by
      have w := cost_step m a R
      rw [s] at w
      omega
    rw [k]
    have e : restrict R f = (fun z => (a.t : ℂ) * (D a.knots).eval z *
        restrict R (slice i (pair a.r a.s) f) z + restrict R (slice i (pair 0 1) f) z) := by
      funext z
      have y := eval_step h a R z
      rw [s] at y
      exact y
    rw [e]
    exact u

theorem low (d : L.Nodup) (h : Multi L f) (m : cost L R < n) :
    Low (restrict R f) n := by
  obtain ⟨P,c,w⟩ := low_cost d h R
  exact ⟨P,by omega,w⟩

variable [AddCommGroup V] [Module ℂ V]

def Reads (R : J → Dial) (F : V →ₗ[ℂ] Family J) :=
  ∀ x, (∀ z, F x (settings R z) = 0) → x = 0

theorem Reads.detect {F : V →ₗ[ℂ] Family J} (h : Reads R F) {x y : V}
    (e : ∀ z, F x (settings R z) = F y (settings R z)) : x = y := by
  apply sub_eq_zero.mp
  apply h
  intro z
  rw [map_sub,Pi.sub_apply,e,sub_self]

assert_kernel_only low
assert_kernel_only Reads.detect
end
end TetraStereo.Clar.Six.Curve
