import TetraStereo.Combinatorics.UniversalPlaneMultiplicityPose

/-!
# Exact count of proper-motion classes for the distance-only assembly

The quotient keeps every label fixed. There is one class per choice of
a satisfying NAE assignment and one independent bit per clause, including
repeated clauses. No count of source disjunctions is inferred. The result
holds for every common squared hub leg length strictly above 5/2.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
open NAE HexagonStrip HexagonCage
noncomputable section
variable {n m : ℕ} (C : Fin m → Clause n) (d : ℝ)

def rigid : Setoid (Realizations C d) where
  r p q := Proper p.val q.val
  iseqv := by
    let a : Sites n m := .inl (.inl 0)
    refine ⟨fun p => ?_,fun {p q} h => ?_,fun {p q r} h g => ?_⟩
    · exact (sameShape_iff a _ _).mp ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    · obtain ⟨e,v⟩ := (sameShape_iff a _ _).mpr h
      exact (sameShape_iff a _ _).mp ⟨fun i j => (e i j).symm,fun i j k => (v i j k).symm⟩
    obtain ⟨e,v⟩ := (sameShape_iff a _ _).mpr h
    obtain ⟨f,w⟩ := (sameShape_iff a _ _).mpr g
    exact (sameShape_iff a _ _).mp
      ⟨fun i j => (e i j).trans (f i j),fun i j k => (v i j k).trans (w i j k)⟩

abbrev Shapes := Quotient (rigid C d)

def orbit (p : Realizations C d) : Shapes C d := Quotient.mk _ p

theorem orbit_eq (p q : Realizations C d) : orbit C d p = orbit C d q ↔ Proper p.val q.val :=
  ⟨Quotient.exact,Quotient.sound (s := rigid C d) (a := p) (b := q)⟩

variable (hd : 5/2 < d)

theorem classify : Function.Bijective (fun x : Codes C => orbit C d (realize C d hd x)) := by
  constructor
  · exact fun _ _ eq => model_unique C d hd ((orbit_eq C d _ _).mp eq)
  intro o
  refine Quotient.inductionOn o fun p => ?_
  obtain ⟨x,mo⟩ := normalized_model C d hd p
  exact ⟨x,((orbit_eq C d p (realize C d hd x)).mpr mo).symm⟩

def bijection : Shapes C d ≃ Solutions C × (Fin m → Bool) :=
  (Equiv.ofBijective _ (classify C d hd)).symm

include hd in
theorem count : Nat.card (Shapes C d) = 2^m * Nat.card (Solutions C) := by
  rw [Nat.card_congr (bijection C d hd),Nat.card_prod,Nat.card_fun]
  simp [mul_comm]

theorem count_exact : Nat.card (Shapes C (41/16)) = 2^m * Nat.card (Solutions C) :=
  count C _ (by norm_num)

assert_kernel_only orbit_eq
assert_kernel_only classify
assert_kernel_only bijection
assert_kernel_only count
assert_kernel_only count_exact
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
