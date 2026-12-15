import TetraStereo.Combinatorics.UniversalPackingDescent

/-!
# What an independent height order forbids

No site can support a linear dependence among its lower neighbors.
The order can contain sites not participating in any distance constraint.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

namespace Net
variable {G : Net I} [DecidableRel G.edge] {p : I → V} [Fintype I]

theorem Independent.eliminate {d : V} {xs : List I} (ok : G.Independent p xs)
    (lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ))
    {i : I} (hi : i ∈ xs) (w : I → ℝ)
    (s : ∀ j, w j ≠ 0 → j ∈ xs ∧ G.edge i j ∧ ⟪d,p j-p i⟫_ℝ < 0)
    (e : ∑ j, w j • (p j-p i) = 0) : ∀ j, w j = 0 := by
  classical
  induction xs with
  | nil => exact (List.not_mem_nil hi).elim
  | cons a xs ih =>
    obtain ⟨g,h⟩ := List.pairwise_cons.mp lt
    rw [Independent] at ok
    rcases List.mem_cons.mp hi with rfl|m
    · let S : Set I := {j | j ∈ G.earlier i xs}
      have support (j : I) (v : w j ≠ 0) : j ∈ S := by
        obtain ⟨l,b,_⟩ := s j v
        apply G.mem_earlier.mpr
        rcases List.mem_cons.mp l with rfl|l
        · exact (G.loopless _ b).elim
        exact ⟨l,b⟩
      have z : ∑ j : S, w j.val • (p j.val-p i) = 0 := by
        have eq := Finset.sum_congr_set S (fun j => w j • (p j-p i))
          (fun j => w j.val • (p j.val-p i)) (fun _ _ => rfl)
          (fun j hj => by dsimp only; rw [show w j = 0 from by_contra (fun n => hj (support j n)),zero_smul])
        exact eq.symm.trans e
      have ind : LinearIndependent ℝ (fun j : S => p j.val-p i) := ok.1
      intro j
      by_contra n
      exact n (Fintype.linearIndependent_iff.mp ind (fun j => w j.val) z ⟨j,support j n⟩)
    refine ih ok.2 h m ?_
    intro j v
    obtain ⟨l,b,t⟩ := s j v
    rcases List.mem_cons.mp l with rfl|l
    · rw [inner_sub_right] at t
      linarith only [g i m,t]
    exact ⟨l,b,t⟩

def EveryHeight (G : Net I) [DecidableRel G.edge] (p : I → V) :=
  ∀ (d : V) (xs : List I), xs.Nodup → (∀ i, i ∈ xs) →
    xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ) → G.Independent p xs

theorem FreeStars.every (h : G.FreeStars p) : G.EveryHeight p :=
  fun _ _ _ _ lt => h.descend lt

assert_kernel_only Independent.eliminate
assert_kernel_only FreeStars.every
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
