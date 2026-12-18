import TetraStereo.Combinatorics.UniversalMolClarSixBasis
import TetraStereo.Combinatorics.UniversalMolClarSixMoment

/-! # A complete supplementary panel of 39 physical moments on fifty sites

All rows use X only at R12 and R19. Thirty rows have weight four
and nine have weight six. The baseline is the full Z distribution.
No bound on ensemble length or reality restriction is imposed.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum
open scoped Classical
noncomputable section

def extraWord (j : Fin 39) := observation 12 19 (spectators j)

theorem cut_sites : AtPair bothX 12 19 := by intro i; simp [bothX]

theorem extra_weight (j : Fin 39) :
    weight (extraWord j) = if j.val < 30 then 4 else 6 := by
  obtain ⟨d,a,b,len⟩ := spectator_spec j
  rw [extraWord,weight_pair d (by decide) a b,len]
  split <;> rfl

theorem extra_real (j : Fin 39) : RealWord (extraWord j) := labels_real _ _

variable {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

def Extra (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s) :=
  ∀ j, read A (matrix (extraWord j)) = read B (matrix (extraWord j))

theorem extra_of_six (h : UpTo 6 A B) : Extra A B := by
  intro j
  apply up_to_iff.mp h
  rw [extra_weight]
  split <;> decide

theorem portrait_of_extra (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (e : Extra A B) : portrait A = portrait B := by
  apply supplementary (portrait_generated ha) (portrait_generated hb)
  · intro x
    rw [portrait_z,portrait_z,z]
  intro j
  obtain ⟨nd,a,b,_⟩ := spectator_spec j
  apply sub_eq_zero.mp
  rw [←row_sub,row_difference (invariant_of_drawn ha) (invariant_of_drawn hb) z
    cut_sites (by decide) nd a b]
  change spectatorSign _ * (read A (matrix (extraWord j)) - read B (matrix (extraWord j))) = 0
  rw [e j,sub_self,mul_zero]

theorem extra_iff (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B) :
    Products A B ↔ SameZ A B ∧ Extra A B := by
  constructor
  · intro h
    refine ⟨fun x => ?_,fun j => products_iff.mp h _ (extra_real j)⟩
    have e := products_grid.mp h (pt (Bonds.flipped x)) (point_grid _)
    simpa only [portrait_z,Support.flipped_twice] using e
  exact fun h => products_of_equal (portrait_of_extra ha hb h.1 h.2)

theorem six_suffice (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (m : UpTo 6 A B) : Products A B :=
  (extra_iff ha hb).mpr ⟨z,extra_of_six m⟩

theorem six_singlet (ha : Support.Drawn G.edge A) (hb : Support.TotalSinglet B)
    (z : SameZ A B) (m : UpTo 6 A B) : Products A B :=
  six_suffice ha (ha.confine Patch50.chart hb z) z m

assert_kernel_only extra_weight
assert_kernel_only extra_iff
assert_kernel_only six_suffice
assert_kernel_only six_singlet
end
end TetraStereo.Clar.Patch50
