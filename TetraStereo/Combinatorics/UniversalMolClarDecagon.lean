import TetraStereo.Combinatorics.UniversalMolClarSolid

/-! # A single deleted bond breaks the unrestricted Clar formula

Take two adjacent hexagons and retain only their outer ten-cycle.
One alternating change is possible but it moves all five right sites.
This graph is a genuine honeycomb subgraph with no alternating sextet.
-/
namespace TetraStereo.Clar.Decagon
open Finset Equiv

abbrev V := Fin 5
def G : Patch V where
  right := ![[0,1],[1,2],[2,3],[3,4],[4,0]]
  left := ![[0,4],[1,0],[2,1],[3,2],[4,3]]
  price := fun _ => 1

def L : V → Point := ![(1,0),(0,1),(1,1),(2,1),(2,0)]
def R : V → Point := ![(0,0),(0,1),(1,1),(2,0),(1,0)]
def chart : Chart G.edge where
  R := R
  L := L
  li := by
    have h : ∀ i j, L i = L j → i = j := by decide +kernel
    exact fun _ _ => h _ _
  ri := by
    have h : ∀ i j, R i = R j → i = j := by decide +kernel
    exact fun _ _ => h _ _
  near := by unfold Patch.edge Neighbor; decide +kernel

def shift : Perm V where
  toFun := ![1,2,3,4,0]
  invFun := ![4,0,1,2,3]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem lower : Pack G.edge 1 := by
  refine ⟨1,fun _ => univ,?_,?_,?_⟩
  · unfold Allowed Patch.edge; decide +kernel
  · exact fun i j h => (h (Subsingleton.elim _ _)).elim
  · intro i
    exact ⟨by simp [internal],shift,by unfold Allowed Patch.edge; decide +kernel,
      by simp [internal],0,mem_univ _,by decide +kernel⟩

theorem mirror : G.mirrored := by unfold Patch.mirrored; decide +kernel
theorem cost : ∀ i, G.check 5 5 [] none i = true := by decide +kernel

theorem no_ring {n : ℕ} (h : Sextets G.edge n) : n = 0 := by
  by_contra hn
  let k : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨P,Q,tag,p,q,stay,move,size⟩ := h
  let S : Finset (Sites V) := univ.filter fun j => Sum.elim (tag ∘ P.symm) tag j = some k
  let A := univ.filter fun i => tag i = some k
  have card : A.card = 3 := size k
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < A.card by omega)
  have he : tag r = some k := (mem_filter.mp hr).2
  have t := cost_bound mirror p q (S := S) (by intro i; simp [S])
    (by intro i; simp [S,stay]) 5 5 [] none r (by simp [S,he])
    (move _ (by simp [he])) (by simp) (.inl rfl) (cost r) A
    (fun i h _ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  simp [G,card] at t

theorem clar : ClarNumber G.edge 0 := by
  refine ⟨⟨1,1,fun _ => none,?_,?_,fun _ => rfl,by simp,fun i => i.elim0⟩,
    fun _ h => (no_ring h).le⟩ <;> unfold Allowed Patch.edge <;> decide +kernel

theorem failure :
    ClarNumber G.edge 0 ∧ Sharp G.edge 1 ∧ ¬ SextetBound G.edge ∧
      ∀ cells, ¬ Hex.Solid chart cells := by
  have no : ¬ SextetBound G.edge := by
    intro h
    obtain ⟨k,hk,le⟩ := h 1 lower
    have := no_ring hk
    omega
  refine ⟨clar,sharp chart lower ?_,no,fun _ h => no (Hex.sextet_bound h)⟩
  intro n p
  have h := p.budget mirror 5 5 cost
  have total : ∑ i, G.price i = 5 := by decide +kernel
  omega

assert_kernel_only failure
end TetraStereo.Clar.Decagon
