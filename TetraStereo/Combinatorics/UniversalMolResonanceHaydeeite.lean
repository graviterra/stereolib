import TetraStereo.Combinatorics.UniversalMolResonanceBenzeneKernel

/-!
# The original bipartite obstruction on a magnetic hexagon

The local J₁ and Jd interactions of Boldrin et al., arXiv:1503.08023,
Fig. 1(a), are the six sides and three diagonals. This is a labelled
subgraph of a solid's exchange model. No isolated ground state is assumed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Haydeeite
open Signed Benzene
abbrev Edge := ℕ × ℕ
abbrev V := Fin 6
def sides : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]
def across : List Edge := [(0,3),(1,4),(2,5)]
def graph := sides ++ across

def edge (i j : V) : Edge := (min i.val j.val,max i.val j.val)

theorem squares : ∀ i j : V, edge i j ∈ graph →
    ∃ k l, [i,j,k,l].Nodup ∧ edge j k ∈ graph ∧ edge k l ∈ graph ∧ edge l i ∈ graph := by
  decide +kernel

def fits (E : List Edge) (P : Drawing) := ∀ i, Valence.SpinSource.pair i (P i) ∈ E

theorem all_pairs : ∀ i j : Signed.Site, Valence.SpinSource.pair i j ∈ graph := by
  decide +kernel

theorem fitted (P : Drawing) : fits graph P := fun i => all_pairs i (P i)

theorem required : ∀ e ∈ graph, ∃ i j, Valence.SpinSource.pair i (rotations j i) = e := by
  decide +kernel

noncomputable section
def permitted (E : List Edge) (a b : Coeff) :=
  (∀ i, a i ≠ 0 → fits E (rotations i)) ∧ (∀ j, b j ≠ 0 → fits E (reflections j))

theorem delete (E : List Edge) (miss : ∃ e ∈ graph, e ∉ E) (a b c d : Coeff)
    (h : permitted E a b) (g : permitted E c d) (same : total a b = total c d) :
    a = c ∧ b = d := by
  obtain ⟨e,he,out⟩ := miss
  obtain ⟨i,j,rfl⟩ := required e he
  have no : ¬ fits E (rotations j) := fun fit => out (fit i)
  exact proper a b c d (.inl ⟨j,(not_not.mp (mt (h.1 j) no)).trans
    (not_not.mp (mt (g.1 j) no)).symm⟩) same

theorem example_ring : (∀ i, fits graph (five i)) ∧ fits graph 1 ∧
    state five signs = v K₁ ∧ v K₁ ≠ 0 ∧
    (∀ z, Rebuild.Shared single (fun _ => 1) z) ∧
    (∀ z, Rebuild.Shared five signs z ↔ ∀ i, z i = z 0) :=
  ⟨fun i => fitted (five i),fitted _,different_intersections⟩

assert_kernel_only squares
assert_kernel_only all_pairs
assert_kernel_only fitted
assert_kernel_only required
assert_kernel_only delete
assert_kernel_only example_ring
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Haydeeite
