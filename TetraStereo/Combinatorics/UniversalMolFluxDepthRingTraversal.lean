import TetraStereo.Combinatorics.UniversalMolFluxDepthRingExchange

/-!
# Reading the decoded signs along the actual closed polygon

Traverse from the end of the forced block. Reverse both order and sign
on the opposite rail. Consequently a cyclic adjacent exchange includes
the cases where the flipped vertex is a common endpoint of the rails.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

variable {n : ℕ}

def around (hn : 3 ≤ n) (w : RailWord n × RailWord n) (i : Fin (4*n+2)) : Bool :=
  if h : i.val < 2 then w.1 ⟨2*n-1+i.val,by unfold top; omega⟩
  else if h' : i.val < 2*n+3 then !w.2 ⟨2*n+2-i.val,by unfold top; omega⟩
  else w.1 ⟨i.val-(2*n+3),by unfold top; omega⟩

theorem traversal (hn : 3 ≤ n) (x : Record n) (i : Fin (4*n+2)) :
    edge x i.val = around hn (toJoint hn x).val i := by
  obtain ⟨w,rfl⟩ := (record n).surjective x
  have step : (toJoint hn (record n w)).val = (fiveWord n w.val.1,w.val.2) := by
    simp only [toJoint,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [step]
  by_cases hi : i.val < width n
  · rw [edge_symbol w ⟨i.val,hi⟩]
    unfold width at hi
    unfold around slot
    dsimp only
    split
    next h =>
      have eq : i.val = 0 ∨ i.val = 1 := by omega
      rcases eq with e|e
      · simp [e,Counting.symbol,Counting.other,fiveWord,block,
          show 2*n-1 ≠ 0 by omega,show 2*n-1 ≠ 1 by omega,show ¬ 2*n-1 ≤ 2*n-2 by omega]
      simp [e,Counting.symbol,Counting.other,fiveWord,block,show 2*n-1 ≠ 0 by omega,show ¬ 2*n-1+1 ≤ 2*n-2 by omega]
    next h =>
      split
      · rfl
      next h' =>
        have eq : i.val - (2*n+3) = 0 ∨ i.val - (2*n+3) = 1 := by omega
        rcases eq with e|e
        · simp [e,Counting.symbol,Counting.other,fiveWord,block]
        simp [e,Counting.symbol,Counting.other,fiveWord,block]
  rw [edge_forced _ (le_of_not_gt hi)]
  unfold width at hi
  simp only [around,dif_neg (show ¬i.val < 2 by omega),
    dif_neg (show ¬i.val < 2*n+3 by omega),fiveWord,block,
    if_neg (show i.val-(2*n+3) ≠ 0 by omega),if_neg (show i.val-(2*n+3) ≠ 1 by omega),
    if_pos (show i.val-(2*n+3) ≤ 2*n-2 by omega)]
  rfl

assert_kernel_only traversal
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

