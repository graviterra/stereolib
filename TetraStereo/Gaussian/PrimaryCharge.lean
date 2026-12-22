import TetraStereo.Gaussian.PrimaryReach
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Graviterra — a sharp incremental bound for companion kernel ranks

Define the generic nullity as the supremum of r(Z) − r(JZ) over
invariant subspaces Z of the domain. Every companion nullity is at least
the generic value times its degree. Its excess is bounded by the increase
in the J-image after adjoining its first-coordinate readouts to the
previous chains. The proof needs only rank-nullity and powers of spaces.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W}

/-- The two rank-nullity identities used are on the pencil and on the
projection deleting its final output coordinate. -/
structure Ranks (A J : V →ₗ[K] W) where
  good : Submodule K V → Prop
  r : Submodule K V → ℝ
  u : Submodule K W → ℝ
  inputs : ∀ n, Submodule K (Vec n V) → ℝ
  outputs : ∀ n, Submodule K (Fin n → W) → ℝ
  mono_r : Monotone r
  mono_u : Monotone u
  mono_in : ∀ n, Monotone (inputs n)
  mono_out : ∀ n, Monotone (outputs n)
  zero : u ⊥ = 0
  bot : good ⊥
  top : good ⊤
  sup : ∀ {Z U}, good Z → good U → good (Z ⊔ U)
  read : ∀ {Z}, good Z → ∀ p n, good (first A J Z p n)
  copies : ∀ {Z}, good Z → ∀ n, outputs n (Submodule.pi Set.univ (fun _ => Z.map J)) =
    (n:ℝ) * u (Z.map J)
  nullity : ∀ {Z}, good Z → ∀ p (n : ℕ), ((n:ℝ)+1)*r Z =
    inputs n (part A J Z p n) + outputs (n+1) (image A J Z p n)
  split : ∀ {Z}, good Z → ∀ p n, outputs (n+1) (image A J Z p n) =
    outputs n ((image A J Z p n).map (removeLast K W n)) +
      u (lastSpace (image A J Z p n))

namespace Ranks
variable (R : Ranks A J) {U Z B : Submodule K V}

def candidates (U : Submodule K V) : Set ℝ :=
  {b | ∃ Z ≤ U, R.good Z ∧ Invariant A J Z ∧ b = R.r Z - R.u (Z.map J)}

def generic (U : Submodule K V) := sSup (R.candidates U)

def excess (U : Submodule K V) (p : K[X]) (n : ℕ) :=
  R.inputs n (part A J U p n) - ((n:ℝ)+1)*R.generic U

theorem nonempty (U : Submodule K V) : (R.candidates U).Nonempty :=
  ⟨_,⊥,bot_le,R.bot,by simp [Invariant],rfl⟩

theorem bdd (U : Submodule K V) : BddAbove (R.candidates U) := by
  refine ⟨R.r U, ?_⟩
  rintro _ ⟨Z,h,_,_,rfl⟩
  exact (sub_le_self _ (R.zero ▸ R.mono_u (show ⊥ ≤ Z.map J from bot_le))).trans (R.mono_r h)

theorem lower (le : Z ≤ U) (ok : R.good Z) (inv : Invariant A J Z) :
    R.r Z - R.u (Z.map J) ≤ R.generic U :=
  le_csSup (R.bdd U) ⟨Z,le,ok,inv,rfl⟩

theorem excess_nonneg (U : Submodule K V) (p : K[X]) (n : ℕ) :
    0 ≤ R.excess U p n := by
  have pos : 0 < (n:ℝ)+1 := by positivity
  apply sub_nonneg.mpr
  rw [mul_comm, ← le_div_iff₀ pos]
  apply csSup_le (R.nonempty U)
  rintro _ ⟨Z,le,ok,inv,rfl⟩
  rw [le_div_iff₀ pos]
  have up := R.mono_out (n+1) (image_le inv p n)
  unfold box at up
  rw [R.copies ok, Nat.cast_succ] at up
  have inside : part A J Z p n ≤ part A J U p n := inf_le_inf_right _ (box_mono le n)
  linarith only [R.mono_in n inside, R.nullity ok p n, up]

theorem lower_image (ok : R.good Z) (inv : Invariant A J Z)
    (le : B ≤ Z) {p : K[X]} {n : ℕ} (supplies : Supplies A J B p n) :
    (n:ℝ)*R.u (Z.map J) + R.u (B.map J) ≤ R.outputs (n+1) (image A J Z p n) := by
  rw [R.split ok, ← R.copies ok]
  exact add_le_add (R.mono_out _ (prefixes inv _ _)) (R.mono_u (last_le supplies le))

theorem charge (ok : R.good U) (base : R.good B) (le : B ≤ U)
    (inv : Invariant A J B) {p : K[X]} {n : ℕ} (supplies : Supplies A J B p n) :
    R.u (B.map J) + R.excess U p n ≤ R.u ((B ⊔ first A J U p n).map J) := by
  let Z := B ⊔ first A J U p n
  have okZ : R.good Z := R.sup base (R.read ok _ _)
  have invZ : Invariant A J Z := invariant_sup inv closed
  have leZ : Z ≤ U := sup_le le first_le
  have same : part A J Z p n = part A J U p n := by
    apply le_antisymm (inf_le_inf_right _ (box_mono leZ n))
    intro x hx
    exact ⟨mem_box.mpr (fun i => (show first A J U p n ≤ Z from le_sup_right)
      (part_first hx i)),hx.2⟩
  have e := R.nullity okZ p n
  rw [same] at e
  have a := mul_le_mul_of_nonneg_left (R.lower leZ okZ invZ)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  have b := R.lower_image okZ invZ (show B ≤ Z from le_sup_left) supplies
  change _ ≤ R.u (Z.map J)
  unfold excess
  linarith only [a,b,e]

end Ranks
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.Ranks.excess_nonneg
#print axioms Graviterra.Primary.Chain.Ranks.lower_image
#print axioms Graviterra.Primary.Chain.Ranks.charge
