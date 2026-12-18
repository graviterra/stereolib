import TetraStereo.Combinatorics.UniversalMolClarTorCostTriples

/-! # The two three-cycles of Q versus R

A string satisfying one drawing satisfies both precisely when
each of the two three-cycles is constant on the right spins.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}

variable {j : Fin h} {x : Torus.State h}

def flatCycles (j : Fin h) (x : Torus.State h) :=
  three (right j 8) (right j 12) (right j 13) x ∧
    three (right j 14) (right j 19) (right j 20) x

def relates (j : Fin h) (x : Torus.State h) :=
  ∀ a b, qStar a = rStar b → x (right j a) = x (right j b)

set_option maxHeartbeats 1200000 in
theorem links : ∀ a b, qStar a = rStar b →
    a = b ∨ (a = 8 ∧ b = 13) ∨ (a = 12 ∧ b = 8) ∨ (a = 13 ∧ b = 12) ∨
      (a = 14 ∧ b = 19) ∨ (a = 19 ∧ b = 20) ∨ (a = 20 ∧ b = 14) := by
  decide +kernel

theorem cycles_iff : flatCycles j x ↔ relates j x := by
  constructor
  · rintro ⟨⟨p,q⟩,⟨r,s⟩⟩ a b f
    rcases links a b f with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact p.trans q
    · exact p.symm
    · exact q.symm
    · exact r
    · exact s
    · exact (r.trans s).symm
  intro t
  exact ⟨⟨(t 12 8 (by decide +kernel)).symm,(t 13 12 (by decide +kernel)).symm⟩,
    ⟨t 14 19 (by decide +kernel),t 19 20 (by decide +kernel)⟩⟩

theorem flat_of_both (q : obeys j qStar x) (r : obeys j rStar x) : flatCycles j x := by
  apply cycles_iff.mpr
  intro a b e
  have p := q a
  have t := r b
  rw [bondOK,e] at p
  rw [bondOK] at t
  simpa using congrArg Bool.not (p.symm.trans t)

theorem both_of_flat (t : flatCycles j x) (g : obeys j qStar x ∨ obeys j rStar x) :
    obeys j qStar x ∧ obeys j rStar x := by
  have m := cycles_iff.mp t
  rcases g with q|r
  · refine ⟨q,fun b => ?_⟩
    obtain ⟨a,p⟩ := qStar.surjective (rStar b)
    have s := q a
    rwa [bondOK,p,m _ _ p] at s
  refine ⟨fun a => ?_,r⟩
  obtain ⟨b,p⟩ := rStar.surjective (qStar a)
  have s := r b
  rwa [bondOK,p,← m _ _ p.symm] at s

theorem flat_match {p q : Weight h} (e : TestsOn (core j) p q) :
    mean p (indicator (flatCycles j)) = mean q (indicator (flatCycles j)) :=
  double_match e (source_in j (a := 8) (by decide)) (source_in j (a := 12) (by decide))
    (source_in j (a := 13) (by decide)) (source_in j (a := 14) (by decide))
    (source_in j (a := 19) (by decide)) (source_in j (a := 20) (by decide))

assert_kernel_only links
assert_kernel_only flat_of_both
assert_kernel_only both_of_flat
assert_kernel_only flat_match
end
end TetraStereo.Clar.TorCost.Locality
