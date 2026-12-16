import TetraStereo.Combinatorics.UniversalMolFluxDepthRingWords

/-!
# Net height along the left rail

Four signs occur once each. The central sign occurs 2n−3 times.
Summing them all once leaves 2n−4 more copies of that sign.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

theorem sum_block (hn : 3 ≤ n) (g : Fin 5 → ℝ) :
    (∑ i : Fin (top n), g (block n i.val)) =
      (∑ j, g j) + (↑(2*n+1 : ℕ) - (5:ℝ)) * g 2 := by
  let a : Fin (top n) := ⟨0,by unfold top; omega⟩
  let b : Fin (top n) := ⟨1,by unfold top; omega⟩
  let c : Fin (top n) := ⟨2*n-1,by unfold top; omega⟩
  let d : Fin (top n) := ⟨2*n,by unfold top; omega⟩
  have terms (i : Fin (top n)) : g (block n i.val) = g 2 +
      (if i = a then g 0 - g 2 else 0) + (if i = b then g 1 - g 2 else 0) +
      (if i = c then g 3 - g 2 else 0) + (if i = d then g 4 - g 2 else 0) := by
    have bound : i.val < 2*n+1 := i.isLt
    simp only [block,Fin.ext_iff,a,b,c,d]
    split_ifs <;> first | omega | ring
  simp only [terms,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_five]
  unfold top
  ring

assert_kernel_only sum_block
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

