import TetraStereo.Combinatorics.UniversalContactIdentity

/-!
# Interpolating the common squared edge in a fan

The tetrahedral lift interpolates every local table. The only free
entry here is the common base. The other tip-to-tip distances are
absent from the local tables and will require a separate range proof.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip Set
open scoped unitInterval
noncomputable section

variable {J : Type} {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}

def Compatible (p q : (Fin 3 ⊕ J) → V) : Prop :=
  ∀ i, 0 ≤ orient (p ∘ cell i) * orient (q ∘ cell i)

def sepSq (p : (Fin 3 ⊕ J) → V) (i j : J) := ‖p (.inr i)-p (.inr j)‖^2

theorem Compatible.symm (h : Compatible p q) : Compatible q p :=
  fun i => by rw [mul_comm]; exact h i

theorem common_lift [Finite J] [Nonempty J] {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hk : ∀ i, 0 < k i)
    (a : ∀ i, Fits s (k i) (p ∘ cell i))
    (b : ∀ i, Fits u (k i) (q ∘ cell i)) (agree : Compatible p q) :
    ∃ γ : Path p q, ∀ (t : I) (i : J), Fits ((1-(t:ℝ))*s+(t:ℝ)*u) (k i) (γ t ∘ cell i) := by
  classical
  letI := Fintype.ofFinite J
  let xs := (Finset.univ : Finset J).toList
  have mem (j : J) : j ∈ xs := by simp [xs]
  have ne : xs ≠ [] := List.ne_nil_of_mem (mem (Classical.arbitrary J))
  have tree := built (show xs.Nodup from Finset.nodup_toList _) ne
  have reg {r : ℝ} {z : (Fin 3 ⊕ J) → V} (hr : 0 < r)
      (c : ∀ i, Fits r (k i) (z ∘ cell i)) : Tree.Regular (xs.map cell) z := by
    intro e h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.dropLast_subset _ h)
    exact (c i).area_pos hr (hk i)
  have same : Coherent (xs.map cell) Tree.volume p q := by
    intro e h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact agree i
  obtain ⟨γ,hγ⟩ := tree.lift p q (reg hs a) (reg hu b) same
  exact ⟨γ,fun t i => (a i).interpolate (b i) (hγ t _ (List.mem_map_of_mem (mem i)))⟩

theorem common_band {s u : ℝ} (hs : s ∈ Icc l L) (hu : u ∈ Icc l L) (t : I) :
    (1-(t:ℝ))*s+(t:ℝ)*u ∈ Icc l L :=
  blend_mem (lo := fun _ _ : Unit => l) (hi := fun _ _ => L)
    (s := fun _ _ => s) (u := fun _ _ => u) (fun _ _ => hs) (fun _ _ => hu) t.property () ()

assert_kernel_only common_lift
assert_kernel_only common_band
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
