import TetraStereo.Combinatorics.UniversalMolClarSixMasterMove

/-! # A two-level construction with one replaceable tangent
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {T : Finset ℂ} {n r : ℕ} {q : ℂ}

theorem unavailable (p : 0 < q.im) (u : q ∉ T) : root q ∉ folded n T := by
  intro h
  rcases mem_union.mp h with i|i
  · have a := (upright_line n).square i
    rw [root_square] at a
    exact p.ne' a
  obtain ⟨z,m,e⟩ := mem_image.mp i
  exact u (root_inj e ▸ m)

theorem build (w : Seed r T) (e : n ≤ 2*r) :
    ∃ S : Finset ℂ, S.card = n+1 + T.card ∧ Grow (n+1) S := by
  obtain ⟨q,h,p,u,f⟩ := displaced w e
  have a : root q ∉ folded n T := unavailable p u
  refine ⟨insert (root q) (folded n T),?_,insert_above (root_above p)
    (folded_above _ w.above),h.1,?_⟩
  · rw [card_insert_of_notMem a,folded_count _ w.above]
    omega
  intro z b
  rcases mem_insert.mp b with rfl|b
  · rw [erase_insert a]
    exact (upright_line _).pencil (by rw [upright_card]) w.above w.flex (by omega)
  rw [erase_insert_of_ne (show root q ≠ z from fun l => a (l.symm ▸ b))]
  rcases mem_union.mp b with i|i
  · exact h.2 ⟨z,i⟩
  obtain ⟨v,t,rfl⟩ := mem_image.mp i
  have y : root v ∉ upright n := disjoint_right.mp
    (upright_disjoint _ w.above) (mem_image_of_mem _ t)
  have d : Above (insert q (T.erase v)) :=
    insert_above p (fun _ j => w.above _ (mem_erase.mp j).2)
  have l : insert (root q) ((folded n T).erase (root v)) =
      upright n ∪ (insert q (T.erase v)).image root := by
    rw [folded,erase_union_distrib,erase_eq_of_notMem y,
      ←image_erase root_inj,image_insert,union_insert]
  rw [l]
  exact (upright_line _).pencil (by rw [upright_card]) d (f v t) (by omega)

theorem construct (w : Seed r T) (p : 0 < n) (e : n ≤ 2*r+1) :
    ∃ S : Finset ℂ, S.card = n + T.card ∧ Grow n S := by
  obtain _|n := n
  · omega
  exact build w (by omega)

assert_kernel_only construct
end
end TetraStereo.Clar.Six.Master
