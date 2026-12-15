import TetraStereo.Combinatorics.UniversalAtlasFiveSharpFour

/-!
# Five labels are necessary even with all orientation bits shared

Five equidistant points require four Euclidean dimensions. Any
proper subset of these labels can be placed on a regular tetrahedron,
so the four-label tests pass even when all ordered volume signs must
be shared. A fourth strictly positive Gram pivot excludes a placement
of all five in three dimensions.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.FiveSharp

open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def D (i j : Fin 5) : ℝ := if i = j then 0 else 8

def tetra : Fin 4 → V :=
  ![!₂[1,1,1],!₂[1,-1,-1],!₂[-1,1,-1],!₂[-1,-1,1]]

theorem regular (i j : Fin 4) :
    ‖tetra i-tetra j‖^2 = if i = j then 0 else 8 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [tetra,Fin.sum_univ_succ,Fin.ext_iff]

private def skip (m i : Fin 5) : Fin 4 :=
  ⟨if i.val < m.val then i.val else i.val-1,by split <;> omega⟩

private theorem skip_inj {m i j : Fin 5} (hi : i ≠ m) (hj : j ≠ m) :
    skip m i = skip m j ↔ i = j := by
  refine ⟨fun h => ?_,fun e => congrArg _ e⟩
  have val := congrArg Fin.val h
  simp only [skip] at val
  split_ifs at val <;> omega

theorem four : AtMost D [] 4 := by
  intro xs len
  have missing : ¬ ∀ i, i ∈ xs := by
    intro full
    have all : xs.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun i => List.mem_toFinset.mpr (full i))
    have bad := (List.toFinset_card_le xs).trans len
    rw [all] at bad
    norm_num at bad
  obtain ⟨m,hm⟩ := not_forall.mp missing
  have eq (i) (hi : i ∈ xs) (j) (hj : j ∈ xs) :
      ‖tetra (skip m i) - tetra (skip m j)‖^2 = D i j := by
    have ii : i ≠ m := fun e => hm (e ▸ hi)
    have jj : j ≠ m := fun e => hm (e ▸ hj)
    simp only [regular,skip_inj ii jj,D]
  refine ⟨tetra ∘ skip m,eq,?_,by simp⟩
  intro i hi j hj same
  have d := eq i hi j hj
  change tetra (skip m i) = tetra (skip m j) at same
  rw [same,sub_self,norm_zero] at d
  by_contra ne
  norm_num [D,ne] at d

theorem impossible : ¬ Global D [] := by
  rintro ⟨q,hq,_⟩
  have d : TableOn D q [0,1,2,3,4] := fun i _ j _ => hq i j
  have g := d.gram
  have a := step_down g (by norm_num [anchored,D,Fin.ext_iff])
  have b := step_down a (by norm_num [residual,anchored,D,Fin.ext_iff])
  have c := step_down b (by norm_num [residual,anchored,D,Fin.ext_iff])
  have z := gram_zero_iff.mp c 4 List.mem_cons_self 4 List.mem_cons_self
  norm_num [residual,anchored,D,Fin.ext_iff] at z

theorem sharp : (∃ b, Oriented D [] b 4) ∧ ¬ Global D [] :=
  ⟨oriented_four_iff.mpr four,impossible⟩

assert_kernel_only regular
assert_kernel_only four
assert_kernel_only impossible
assert_kernel_only sharp

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.FiveSharp
