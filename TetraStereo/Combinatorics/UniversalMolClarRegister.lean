import TetraStereo.Combinatorics.UniversalMolClarLowBit

/-! # Certified packed permutations for large row sets

Explicitly supplied permutations can replace the full search for a
row-rank lower bound. We check every edge and each left inverse.
-/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset
open scoped Classical
section

def field (n b p : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((p >>> (b*i.val)) % (2^b)) % (n+1),Nat.mod_lt _ (by omega)⟩

variable {n : ℕ} {g : Patch (Fin (n+1))} {w : Tests (n+1)}

abbrev Record := ℕ × ℕ

def legal (g : Patch (Fin (n+1))) (b : ℕ) (r : Record) : Bool :=
  (List.finRange (n+1)).all fun i =>
    (g.right i).contains (field n b r.1 i) && field n b r.2 (field n b r.1 i) == i

def registered (w : Tests (n+1)) (b : ℕ) (R : List Record) :=
  R.map fun r => mask w (field n b r.1)

theorem valid {r : Record} {b : ℕ} (h : legal g b r = true) :
    ∃ P : Drawing g.edge, (P.val : Fin (n+1) → Fin (n+1)) = field n b r.1 := by
  simp only [legal,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
    List.contains_iff_mem,beq_iff_eq] at h
  have inv : Function.LeftInverse (field n b r.2) (field n b r.1) := fun i => (h i).2
  let P := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inv.injective)
  exact ⟨⟨P,fun i => (h i).1⟩,rfl⟩

theorem register_subset {R : List Record} {b : ℕ} (h : R.all (legal g b) = true) :
    registered w b R ⊆ masks g w := by
  intro a m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  obtain ⟨P,eq⟩ := valid (List.all_eq_true.mp h r hr)
  exact List.mem_map.mpr ⟨_,Search.mem_all.mpr ⟨P,eq⟩,rfl⟩

assert_kernel_only register_subset
end
end TetraStereo.Clar.Packed
