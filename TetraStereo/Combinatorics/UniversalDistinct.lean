import TetraStereo.Combinatorics.UniversalOrbitLaw
import Mathlib.Data.List.Nodup

/-! # Counting distinct labelled histories before taking symmetries -/
namespace TetraStereo.Combinatorics.Universal.Diamond
variable {m : ℕ} {x : Grid} {s : Bool} {h l : Letters}

theorem Trace.suffix (t : Trace l m x s h) : l.drop m = h := by
  induction t with
  | done => rfl
  | @step m _ _ _ _ _ _ ih => rw [← List.drop_drop,ih]; rfl

theorem paths_nodup (m : ℕ) (x : Grid) (s : Bool) (h : Letters) :
    (paths m x s h).Nodup := by
  induction m generalizing x s h with
  | zero => rw [paths]; split <;> simp
  | succ m ih =>
    rw [paths]
    split
    · apply List.nodup_flatMap.mpr
      constructor
      · intro i _
        split
        · exact ih ..
        · exact List.nodup_nil
      have h₀ : ([0,1,2,3] : Letters).Nodup := by decide
      refine h₀.imp ?_
      intro i j ne last hi hj
      change last ∈ (if legal h i then paths m (advance x s i) (!s) (i::h) else []) at hi
      change last ∈ (if legal h j then paths m (advance x s j) (!s) (j::h) else []) at hj
      split at hi <;> try contradiction
      split at hj <;> try contradiction
      exact ne (List.cons.inj ((trace_iff.mpr hi).suffix.symm.trans
        (trace_iff.mpr hj).suffix)).1
    · exact List.nodup_nil

def starts : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]

theorem starts_iff : ∀ a : Fin 4 × Fin 4, a ∈ starts ↔ a.1 ≠ a.2 := by
  rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide

def candidates := starts.flatMap fun a => chunk a.1 a.2

theorem mem_candidates :
    l ∈ candidates ↔ Trace l 14 (0,0,0) false [] ∧ wrap l = true := by
  rw [candidates,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,j⟩,hs,hl⟩
    obtain ⟨t,hw⟩ := List.mem_filter.mp hl
    have ne : i ≠ j := (starts_iff _).mp hs
    exact ⟨.step (j:=i) (by simp [legal])
      (.step (j:=j) (by simp [legal,ne]) (trace_iff.mpr t)),hw⟩
  rintro ⟨t,hw⟩
  cases t with
  | @step _ _ _ _ i _ rest =>
    cases rest with
    | @step _ _ _ _ j ok tail =>
      have ne : i ≠ j := by simpa [legal,ne_comm] using ok
      exact ⟨(i,j),(starts_iff _).mpr ne,List.mem_filter.mpr ⟨trace_iff.mp tail,hw⟩⟩

theorem distinct_count : candidates.Nodup ∧ candidates.length = 168 := by
  have nd : starts.Nodup := by decide +kernel
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => List.Nodup.filter _ (paths_nodup ..),nd.imp ?_⟩
    intro a b ne last ha hb
    have qa : last.drop 12 = [a.2,a.1] :=
      (trace_iff.mpr (List.mem_filter.mp ha).1).suffix
    have qb : last.drop 12 = [b.2,b.1] :=
      (trace_iff.mpr (List.mem_filter.mp hb).1).suffix
    have he := qa.symm.trans qb
    simp only [List.cons.injEq] at he
    exact ne (Prod.ext he.2.1 he.1)
  have len (xs : List (Fin 4 × Fin 4)) (sub : xs ⊆ starts) :
      (xs.flatMap fun a => chunk a.1 a.2).length = xs.length * 14 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have h := (starts_iff a).mp (sub (by simp))
      rw [List.flatMap_cons,List.length_append,(certificate _ _ h).2,
        ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)),List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [candidates,len starts (fun _ h => h)]
  rfl

assert_kernel_only mem_candidates
assert_kernel_only distinct_count
end TetraStereo.Combinatorics.Universal.Diamond
