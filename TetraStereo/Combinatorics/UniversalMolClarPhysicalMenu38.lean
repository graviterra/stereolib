import TetraStereo.Combinatorics.UniversalMolClarPhysicalWitness38
import TetraStereo.Combinatorics.UniversalMolClarMenu38

/-! # The minimal two-setting menu on 38 physical spins

The computational part reports 4,837 outcomes. The single additional
probability has X on R3,L4 and any choice of the two signs.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product Patch38
open scoped Classical ComplexConjugate
noncomputable section

variable {a b : ℕ} {A : Ens (Bits Idx) a} {B : Ens (Bits Idx) b}

theorem repair38 (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (z : SameZ A B)
    {x y : Bool} (e : read A (edgeTest 3 4 x y) = read B (edgeTest 3 4 x y)) :
    Tables A B :=
  amend Patch38.loss (sub_ne_zero.mp (by rw [Patch38.extra]; norm_num)) ha ma hb mb z e

def menu38 (x y : Bool) : Option (Fin 4837) → Obs (Bits Idx)
  | none => edgeTest 3 4 x y
  | some k => effect (setting (fun _ => false) (Bonds.flipped (Packed.outcome trials (k.val+1))))

theorem menu_z38 (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    {x y : Bool} (e : ∀ k : Fin 4837, read A (menu38 x y (some k)) = read B (menu38 x y (some k))) :
    SameZ A B := by
  apply same_z.mpr
  apply Patch38.certificate.selected (e := duo r s) _ Patch38.loss
    (represented ha ma) (represented hb mb)
  · intro k pos lt
    change k < 4838 at lt
    have eq := e ⟨k-1,by omega⟩
    simp only [menu38,Nat.sub_add_cancel pos,computational,Quantum.read,pair_single,z_read] at eq
    exact Complex.ofReal_injective eq
  · rw [second_key]
    decide +kernel

theorem menu_complete38 (x y : Bool) : Complete G.edge (menu38 x y) := by
  intro _ _ _ _ ha ma hb mb e
  exact repair38 ha ma hb mb (menu_z38 ha ma hb mb (fun k => e (some k))) (x := x) (y := y) (e none)

theorem least38 {T : Type*} [Fintype T] (S : T → Finset (Sites Idx)) (a z : T → Bits Idx)
    (h : Complete G.edge (fun i => marginal (S i) (a i) (z i))) :
    4838 ≤ Fintype.card T := by
  have d := marginal_lower Patch38.chart S a z h
  rw [Patch38.count] at d
  exact d

assert_kernel_only repair38
assert_kernel_only menu_complete38
assert_kernel_only least38
end
end TetraStereo.Clar.Physical
