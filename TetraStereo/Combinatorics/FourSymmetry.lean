import TetraStereo.Combinatorics.FourPanel

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

def perm (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q)) (z : Grid p q) : Grid p q :=
  fun i j => z (a i) (b j)
variable (a : Equiv.Perm (Fin p)) (b : Equiv.Perm (Fin q)) (z : Grid p q)

theorem perm_row (i) : row (perm a b z) i = row z (a i) :=
  Equiv.sum_comp b (z (a i))
theorem perm_split (i) : splitMass (perm a b z) i = splitMass z (a i) := by
  rw [splitMass,perm_row,splitMass]
  exact congrArg (_ - ·) (Equiv.sum_comp b (fun j => z (a i) j ^ 2))
theorem perm_den : den (perm a b z) = den z := by
  simp only [den,perm_row,perm_split]
  exact Equiv.sum_comp a (fun i => row z i * splitMass z i)
theorem perm_num : num (perm a b z) = num z := by
  simp only [num,perm_row,perm_split]
  exact Equiv.sum_comp a (fun i => row z i ^ 2 * splitMass z i)
theorem perm_energy : energy (perm a b z) = energy z := by
  simp only [energy,perm_row]
  exact Equiv.sum_comp a (fun i => row z i ^ 2)
theorem perm_cube : cube (perm a b z) = cube z := by
  simp only [cube,perm_row]
  exact Equiv.sum_comp a (fun i => row z i ^ 3)
theorem perm_mass : mass (perm a b z) = mass z := by
  simp only [mass,perm_row]
  exact Equiv.sum_comp a (row z)

theorem anonymous : readout (perm a b z) = readout z := by
  have e : rev (perm a b z) = perm a b (rev z) := rfl
  have f (x : Grid p q) : tr (perm a b x) = perm b a (tr x) := rfl
  simp only [readout,pair,e,f,perm_mass,perm_cube,perm_energy,perm_den,perm_num]

/-- No labels are needed, even within individual cells. -/
theorem rename {S : Type} [Fintype S] (r : S → Fin p) (c : S → Fin q)
    (h : ℕ) (u : Equiv.Perm S) (hr : ∀ s, r (u s) = a (r s))
    (hc : ∀ s, c (u s) = b (c s)) (w : S → Bool) :
    observe r c h (w ∘ u) = observe r c h w := by
  have eq : panel r c h (w ∘ u) = perm a b (panel r c h w) := by
    funext i j
    unfold panel perm
    congr 1
    refine sum_bij' (fun s _ => u s) (fun s _ => u.symm s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simpa only [cell,mem_filter,mem_univ,true_and,hr,hc,Equiv.apply_eq_iff_eq] using hs
    · intro s hs
      simp only [cell,mem_filter,mem_univ,true_and] at hs ⊢
      exact ⟨a.injective (by rw [← hr,Equiv.apply_symm_apply,hs.1]),
        b.injective (by rw [← hc,Equiv.apply_symm_apply,hs.2])⟩
    · exact fun s _ => u.symm_apply_apply s
    · exact fun s _ => u.apply_symm_apply s
    · exact fun _ _ => rfl
  exact (congrArg readout eq).trans (anonymous a b _)

assert_kernel_only rename

end
end TetraStereo.Four
