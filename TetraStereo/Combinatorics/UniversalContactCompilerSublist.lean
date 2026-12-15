import TetraStereo.Combinatorics.UniversalContactCompilerExamples

/-!
# Unbounded obstructions in the complete constraint list

The candidate subsets may discard any constraints, including shared
frame and tip constraints. Each retained constraint needs at most one
contact from the cycle, so the shorter list still has an injective
realization at every allowed parameter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data.Examples

open HexagonStrip UniversalStereo Set Encoding.Odd

private theorem compress {A E : Type} {cs fixed : List A} {es : List E} {f : E → A}
    (sub : cs ⊆ fixed ++ es.map f) :
    ∃ short : List E, short.length ≤ cs.length ∧ cs ⊆ fixed ++ short.map f := by
  induction cs with
  | nil => exact ⟨[],le_rfl,List.nil_subset _⟩
  | cons c cs ih =>
    obtain ⟨short,len,rest⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    rcases List.mem_append.mp (sub List.mem_cons_self) with left|right
    · refine ⟨short,len.trans (by simp),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact List.mem_append_left _ left
      exact rest h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp right
    refine ⟨e::short,Nat.succ_le_succ len,?_⟩
    intro a ha
    rw [List.map_cons,List.mem_append]
    rcases List.mem_cons.mp ha with rfl|h
    · exact Or.inr List.mem_cons_self
    exact (List.mem_append.mp (rest h)).imp_right (List.mem_cons_of_mem _)

variable {n : ℕ}

private def contact (x : Vertex n) : Constraint (Fin 3 ⊕ Vertex n) :=
  .dot (.inr x) (.inr (x+1)) (.inr x) (.closed 1 4)

private theorem split_list (es : List (Vertex n)) :
    (cycleData es).constraints =
      (cycleData (n := n) []).constraints ++ es.map contact := by
  simp only [constraints,onSites,cycleData,List.map_nil,List.append_nil,
    List.append_assoc,List.cons_append]
  rfl

theorem any_sublist {cs : List (Constraint (Fin 3 ⊕ Vertex n))}
    (sub : cs ⊆ (cycleData (n := n) (List.finRange (2*n+3))).constraints)
    (small : cs.length < 2*n+3) {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    ∃ p, Realizes cs p ∧ AtBase (fun x => (Encoding.Odd.k n x : ℝ)) s p := by
  rw [split_list] at sub
  obtain ⟨short,len,cover⟩ := compress sub
  rw [← split_list] at cover
  obtain ⟨p,hp,inj,base⟩ := proper_at (len.trans_lt small) hs
  rw [← cycle_region] at hp
  have all := (realizes_iff (cycle_listed short) p).mpr ⟨inj,hp⟩
  exact ⟨p,⟨inj,fun _ h => all.2 _ (cover h)⟩,base⟩

/-- Any proposed local test size m is insufficient even for lists of
closed squared-distance constraints with distinct sites. -/
theorem no_finite_local_bound (m : ℕ) :
    ∃ n : ℕ, ∃ atoms : List (Fin 3 ⊕ Vertex n), ∃ cs : List (Constraint (Fin 3 ⊕ Vertex n)),
      (∀ x, x ∈ atoms) ∧ ¬ (compile atoms cs).Sat ∧
      ∀ part : List (Constraint (Fin 3 ⊕ Vertex n)), part ⊆ cs →
        part.length ≤ m → (compile atoms part).Sat := by
  let es : List (Vertex m) := List.finRange (2*m+3)
  have full := (cycle_listed es).atoms
  refine ⟨m,(cycleData es).atoms,(cycleData es).constraints,full,
    solveM_rejects_compile (cycle_listed es) (cycle_full m),?_⟩
  intro part sub small
  obtain ⟨p,hp,_⟩ := any_sublist sub (by omega) (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)
  exact (existence_iff _ _ full).mpr ⟨p,hp⟩

assert_kernel_only any_sublist
assert_kernel_only no_finite_local_bound

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data.Examples
