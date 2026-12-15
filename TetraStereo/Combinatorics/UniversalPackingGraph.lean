import TetraStereo.Combinatorics.UniversalPackingHemisphere
import TetraStereo.Combinatorics.UniversalPackingSort

/-!
# Choosing earlier neighbors directly from a drawing

Sort from high to low. A row at i reads only lower neighbors. Their
displacements pair positively with the reverse height axis. A right
angle between two incident bonds is allowed.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

structure Net (I : Type) where
  edge : I → I → Prop
  loopless : ∀ i, ¬ edge i i
  symm : ∀ {i j}, edge i j → edge j i
  sq : I → I → ℚ
  rev : ∀ i j, sq i j = sq j i

namespace Net
variable (G : Net I)

def Nonacute (p : I → V) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0

def Lengths (p : I → V) : Prop :=
  ∀ i j, G.edge i j → ‖p i-p j‖^2 = (G.sq i j : ℝ)

def On (xs : List I) (p : I → V) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, G.edge i j → ‖p i-p j‖^2 = (G.sq i j : ℝ)

theorem on_full {xs : List I} (h : ∀ i, i ∈ xs) (p : I → V) : G.On xs p ↔ G.Lengths p := by
  simp only [On,Lengths,h,true_implies]

variable [DecidableRel G.edge]

def earlier (i : I) (xs : List I) := xs.filter fun j => decide (G.edge i j)

@[simp] theorem mem_earlier {i j : I} {xs : List I} :
    j ∈ G.earlier i xs ↔ j ∈ xs ∧ G.edge i j := by simp [earlier]

theorem on_cons (i : I) (xs : List I) (q : I → V) :
    G.On (i::xs) q ↔ (∀ j ∈ G.earlier i xs, ‖q i-q j‖^2 = (G.sq i j : ℝ)) ∧ G.On xs q := by
  constructor
  · intro h
    exact ⟨fun j hj => h _ List.mem_cons_self _ (List.mem_cons_of_mem _ ((G.mem_earlier.mp hj).1))
      (G.mem_earlier.mp hj).2,fun j hj k hk => h _ (List.mem_cons_of_mem _ hj) _
        (List.mem_cons_of_mem _ hk)⟩
  rintro ⟨a,b⟩ j hj k hk g
  rcases List.mem_cons.mp hj with rfl|u <;> rcases List.mem_cons.mp hk with rfl|v
  · exact (G.loopless _ g).elim
  · exact a k (G.mem_earlier.mpr ⟨v,g⟩)
  · rw [norm_sub_rev,G.rev]
    exact a j (G.mem_earlier.mpr ⟨u,G.symm g⟩)
  exact b j u k v g

theorem lower_independent {p : I → V} (h : G.Nonacute p) {i : I} {xs : List I} {d : V}
    (lt : ∀ j ∈ xs, ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ) :
    LinearIndependent ℝ (fun j : {j // j ∈ G.earlier i xs} => p j.val-p i) := by
  apply hemisphere (d:=-d)
  · intro j
    rw [inner_neg_left,inner_sub_right]
    linarith only [lt j.val (G.mem_earlier.mp j.property).1]
  intro j k e
  exact h i j.val k.val (G.mem_earlier.mp j.property).2
    (G.mem_earlier.mp k.property).2 (fun z => e (Subtype.ext z))

assert_kernel_only on_cons
assert_kernel_only lower_independent
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
