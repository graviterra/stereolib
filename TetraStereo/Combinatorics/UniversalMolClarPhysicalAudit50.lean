import TetraStereo.Combinatorics.UniversalMolClarPhysicalTogether50

/-! # Seven comparisons are necessary and sufficient to audit every pair

A comparison certifies a failing setting if the two matching
mixtures agree in Z and in that setting, yet differ somewhere
in the X/Z tables. Seven explicit pure comparisons cover every
failure. Even arbitrary mixed comparisons cannot reduce the number.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50
open scoped Classical
noncomputable section

def first (t : Fin 7) :=
  ray (P (examples t)) (Q (examples t)) (R (examples t)) (S (examples t))
def second (t : Fin 7) :=
  ray (R (examples t)) (S (examples t)) (P (examples t)) (Q (examples t))

def Distinct {r s : ℕ} (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s) :=
  Support.Drawn G.edge A ∧ read A eye = 1 ∧ Support.Drawn G.edge B ∧ read B eye = 1 ∧
    SameZ A B ∧ ¬Tables A B

theorem different (t : Fin 7) : Distinct (first t) (second t) := by
  have u := equal (examples t)
  have v : collision (R (examples t)) (S (examples t)) (P (examples t)) (Q (examples t)) :=
    Eq.symm u
  exact ⟨drawn_state ..,u.unit,drawn_state ..,v.unit,u.same,u.not_tables (separate _)⟩

theorem detect {i j : Site} (h : i ≠ j) :
    SufficientPair G.edge i j ↔ ∀ t, ¬Probe.Joint (first t) (second t) i j := by
  constructor
  · intro d t m
    obtain ⟨a,ma,b,mb,e,n⟩ := different t
    exact n (d _ _ _ _ a ma b mb e m)
  intro d
  apply (criterion h).mpr
  intro t
  have v := ((equal (examples t)).multipartite h).mp (mt variation_zero.mp (d t))
  have k := checked t
  refine ⟨color_eq k v.1,fun m => v.2 ?_⟩
  exact (rooted k i).trans (m.symm ▸ (rooted k j).symm)

variable {T : Type*} {r s : T → ℕ}
  {A : (t : T) → Ens (Bits Idx) (r t)} {B : (t : T) → Ens (Bits Idx) (s t)}

def Audit (A : (t : T) → Ens (Bits Idx) (r t)) (B : (t : T) → Ens (Bits Idx) (s t)) :=
  ∀ i j, i ≠ j → ¬SufficientPair G.edge i j →
    ∃ t, Distinct (A t) (B t) ∧ Probe.Joint (A t) (B t) i j

theorem pure_audit : Audit first second := by
  intro i j h u
  obtain ⟨t,d⟩ := not_forall.mp (mt (detect h).mpr u)
  exact ⟨t,different t,not_not.mp d⟩

theorem audit_lower [Fintype T] (d : Audit A B) : 7 ≤ Fintype.card T := by
  choose w hw using fun k => d _ _ (distinct k) (fails k)
  have inj : Function.Injective w := by
    intro t u m
    obtain ⟨⟨a,ma,b,mb,e,n⟩,x⟩ := hw t
    have y := (hw u).2
    rw [←m] at y
    exact no_common_failure (t := t) (u := u) a ma b mb e n x y
  simpa using Fintype.card_le_of_injective w inj

theorem audit_minimum :
    IsLeast {n : ℕ | ∃ (r s : Fin n → ℕ) (A : (t : Fin n) → Ens (Bits Idx) (r t))
      (B : (t : Fin n) → Ens (Bits Idx) (s t)), Audit A B} 7 := by
  refine ⟨⟨_,_,first,second,pure_audit⟩,?_⟩
  rintro n ⟨_,_,A,B,d⟩
  simpa using audit_lower d

assert_kernel_only detect
assert_kernel_only pure_audit
assert_kernel_only audit_lower
assert_kernel_only audit_minimum
end
end TetraStereo.Clar.Physical.Tile
