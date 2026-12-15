import TetraStereo.Combinatorics.UniversalFlipFanRealize

/-!
# Two cells with distinct flattening parameters

On their own both cells can flatten in the band [1,3]. With the
common face imposed only the second can flatten. All four strict
orientation patterns are attained at the same AB parameter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

variable {J : Type*}

theorem strict_endpoints {l L : ℝ} {k : J → ℝ} (hl : 0 < l) (hL : l ≤ L) (hl' : l < 4)
    (hk : ∀ j, 0 < k j) (bound : ∀ j, l < 4-k j) (b : J → Bool) :
    ∃ p, Model l L k p ∧ ∀ j, if b j then 0 < orient (p ∘ cell j)
      else orient (p ∘ cell j) < 0 := by
  obtain ⟨p,h⟩ := exists_marked_fan k l hl hl' hk (fun j => (bound j).le) b
  refine ⟨p,⟨l,⟨le_rfl,hL⟩,fun j => (h j).1⟩,fun j => ?_⟩
  have ne : orient (p ∘ cell j) ≠ 0 := mt ((h j).1.flat_iff hl (hk j)).mp (bound j).ne
  have mark := (h j).2
  split at mark
  · rename_i e
    simpa [e] using lt_of_le_of_ne mark ne.symm
  rename_i e
  simpa [e] using lt_of_le_of_ne mark ne

def pair (b : Bool) : ℝ := if b then 2 else 1

theorem pair_pos (b : Bool) : 0 < pair b := by
  cases b <;> norm_num [pair]

theorem pair_endpoints (b : Bool → Bool) :
    ∃ p, Model 1 3 pair p ∧ ∀ j, if b j then 0 < orient (p ∘ cell j)
      else orient (p ∘ cell j) < 0 :=
  strict_endpoints (by norm_num) (by norm_num) (by norm_num) pair_pos
    (fun j => by cases j <;> norm_num [pair]) b

theorem pair_flat (j : Bool) :
    (∃ p, Model 1 3 pair p ∧ orient (p ∘ cell j) = 0) ↔ j = true := by
  rw [flat_model_iff 1 3 pair (by norm_num) pair_pos j]
  cases j <;> norm_num [pair,Set.mem_Icc,Bool.forall_bool]

theorem pair_local_flat (j : Bool) :
    ∃ s ∈ Set.Icc (1:ℝ) 3, ∃ p, Fits s (pair j) p ∧ orient p = 0 := by
  have bounds : 4-pair j ∈ Set.Icc (1:ℝ) 3 := by
    cases j <;> norm_num [pair,Set.mem_Icc]
  have pos : 0 < 4-pair j := zero_lt_one.trans_le bounds.1
  obtain ⟨p,h⟩ := exists_fan (fun _ : Unit => pair j) (4-pair j) pos
    (sub_lt_self _ (pair_pos j)) (fun _ => pair_pos j) (fun _ => le_rfl)
  exact ⟨_,bounds,_,h (),((h ()).flat_iff pos (pair_pos j)).mpr rfl⟩

assert_kernel_only strict_endpoints
assert_kernel_only pair_endpoints
assert_kernel_only pair_flat
assert_kernel_only pair_local_flat

end TetraStereo.Combinatorics.Universal.Flip.Fan
