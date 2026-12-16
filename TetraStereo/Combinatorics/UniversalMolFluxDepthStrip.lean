import TetraStereo.Combinatorics.UniversalMolFluxDepthGraph

/-!
# Three neighbors suffice when horizontal edges are allowed

Make one copy of a site per possible neighbor. Chain copies together
by horizontal bonds. Each copy has at most two such neighbors and
one external neighbor. Coincident heights never require coincident
spatial sites.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


variable {K I : Type} {d : K → ℝ}
namespace Strip
variable [Fintype I] (B : I → I → Prop)

noncomputable def num (i : I) : ℕ := (Fintype.equivFin I i).val

theorem num_inj : Function.Injective (num (I := I)) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)

def edge (p q : I × I) : Prop :=
  (p.1 = q.1 ∧ num q.2 = num p.2 + 1) ∨ (p.swap = q ∧ B p.1 p.2)

theorem degree : Cap (edge B) 3 := by
  classical
  intro p
  let pick (m : ℕ) := if h : m < Fintype.card I then
    (Fintype.equivFin I).symm ⟨m,h⟩ else p.2
  have recover (i : I) : pick (num i) = i := by
    simp [pick,num]
  refine ⟨insert (p.1,pick (num p.2 - 1)) (insert (p.1,pick (num p.2 + 1)) {p.swap}),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  intro q h
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases h with (⟨e,h⟩|⟨e,_⟩)|(⟨e,h⟩|⟨e,_⟩)
  · exact Or.inr (Or.inl (Prod.ext e.symm (by rw [← h,recover])))
  · exact Or.inr (Or.inr e.symm)
  · exact Or.inl (Prod.ext e (by rw [h,Nat.add_sub_cancel,recover]))
  exact Or.inr (Or.inr (by rw [← e,Prod.swap_swap]))

theorem constant {x : I → ℝ} {y : I × I → ℝ}
    (h : Copies (edge B) (fun p => x p.1) y) (i j : I) : y (i,j) = y (i,i) := by
  have root (u : I) (hu : num u = 0) (v : I) : y (i,v) = y (i,u) := by
    generalize hv : num v = m
    induction m generalizing v with
    | zero => rw [num_inj (hv.trans hu.symm)]
    | succ m ih =>
      have lt : m < Fintype.card I := Nat.lt_trans (by omega : m < num v)
        (Fintype.equivFin I v).isLt
      let w := (Fintype.equivFin I).symm ⟨m,lt⟩
      have hw : num w = m := by simp [num,w]
      have eq := h (i,w) (i,v) (Or.inl ⟨rfl,by simp [hw,hv]⟩)
      simp [sub_eq_zero] at eq
      exact eq.trans (ih w hw)
  let z := (Fintype.equivFin I).symm ⟨0,Fintype.card_pos_iff.mpr ⟨i⟩⟩
  have hz : num z = 0 := by simp [z,num]
  exact (root z hz j).trans (root z hz i).symm

end Strip

theorem three_iff (d : K → ℝ) (n : ℕ) :
    GraphBound d true 3 n ↔ BoundedLevels d n := by
  classical
  refine ⟨fun h S => ?_,fun h => h.graph true 3⟩
  let B (i j : ↥S) := ∃ k, j.val = i.val + d k
  let x (p : ↥S × ↥S) := p.1.val
  have legal : Legal d true (Strip.edge B) x := by
    rintro p q (⟨eq,_⟩|⟨rfl,k,hk⟩)
    · exact Or.inl ⟨rfl,by simp [x,eq]⟩
    exact Or.inr ⟨k,Or.inl hk⟩
  obtain ⟨y,hy,b⟩ := h _ _ _ (Strip.degree B) legal
  let f (z : ℝ) := if hz : z ∈ S then y (⟨z,hz⟩,⟨z,hz⟩) else 0
  have same (i j : ↥S) : y (i,j) = f i.val := by
    simp [f,i.property,Strip.constant B (x := fun a => a.val) hy i j]
  refine ⟨f,?_,(Finset.card_le_card ?_).trans b⟩
  · intro z k hz ht
    let i : ↥S := ⟨z,hz⟩
    let j : ↥S := ⟨z + d k,ht⟩
    have eq := hy (i,j) (j,i) (Or.inr ⟨rfl,k,rfl⟩)
    rw [same,same] at eq
    simpa [x,i,j,sq_eq_sq_iff_eq_or_eq_neg] using eq
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨(⟨z,hz⟩,⟨z,hz⟩),Finset.mem_univ _,same _ _⟩

theorem three_levels [Fintype K] (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (n : ℕ) :
    GraphBound d true 3 n ↔ LinearIndependent ℚ d ∧ 2 ^ Fintype.card K ≤ n :=
  (three_iff d n).trans (levels_iff pos inj n)

assert_kernel_only Strip.degree
assert_kernel_only Strip.constant
assert_kernel_only three_iff
assert_kernel_only three_levels
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

