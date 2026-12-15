import TetraStereo.Combinatorics.UniversalAtlasRecover

/-!
# Four-row dependence and the fixed-point test

The reconstruction of an arbitrary table is unchanged by any alteration
outside its base and pivot rows. This property holds even for malformed
tables. For an injective Euclidean realization the same rows also determine
the unique realizable completion.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

variable {I α : Type} [Field α] [LinearOrder α]

/-- Only the diagonal and at most `k` rows affect the output. -/
theorem reads_gram (xs : List I) (K : I → I → α) (k : ℕ) :
    ∃ rows : List I, rows.length ≤ k ∧
      ∀ G : I → I → α, (∀ i, G i i = K i i) →
        (∀ a ∈ rows, ∀ i, G a i = K a i) → recover xs G k = recover xs K k := by
  induction k generalizing K with
  | zero => exact ⟨[],le_rfl,fun _ _ _ => rfl⟩
  | succ k ih =>
    cases step : pivot xs K with
    | none =>
      refine ⟨[],Nat.zero_le _,fun G diag _ => ?_⟩
      have stop : pivot xs G = pivot xs K := by simp only [pivot,diag]
      rw [recover,recover,stop,step]
    | some a =>
      obtain ⟨rows,size,read⟩ := ih (reduce K a)
      refine ⟨a::rows,Nat.succ_le_succ size,fun G diag hold => ?_⟩
      have agree : pivot xs G = pivot xs K := by simp only [pivot,diag]
      have row := hold a List.mem_cons_self
      have piece (i j) : term G a i j = term K a i j := by simp only [term,row]
      have next (i j) (eq : G i j = K i j) : reduce G a i j = reduce K a i j := by
        rw [reduce,reduce,eq,piece]
      have result := read (reduce G a) (fun i => next i i (diag i))
        (fun b hb i => next b i (hold b (List.mem_cons_of_mem _ hb) i))
      funext i j
      simp only [recover,agree,step,piece,result]

variable [DecidableEq I]

theorem reads_four (xs : List I) (o : I) (B : I → I → α) :
    ∃ rows : List I, rows.length ≤ 4 ∧
      ∀ C : I → I → α, (∀ a ∈ rows, ∀ i, C a i = B a i) →
        rebuild xs o C = rebuild xs o B := by
  obtain ⟨rows,size,read⟩ := reads_gram xs (seed B o) 3
  refine ⟨o::rows,Nat.succ_le_succ size,fun C hold => ?_⟩
  have base := hold o List.mem_cons_self
  have diag (i) : seed C o i i = seed B o i i := by simp [seed,base]
  have row (a) (ha : a ∈ rows) (i) : seed C o a i = seed B o a i := by
    simp only [seed,base,hold a (List.mem_cons_of_mem _ ha)]
  exact congrArg distances (read (seed C o) diag row)

variable {D : I → I → ℝ} {xs : List I}

theorem metric_iff_rebuild (full : ∀ i, i ∈ xs) (o : I) :
    MetricPose D ↔ (∀ i j, i ≠ j → 0 < D i j) ∧ rebuild xs o D = D := by
  constructor
  · intro h
    obtain ⟨_,_,read⟩ := sparse full o h
    exact ⟨((metric_iff o full).mp h).1.pos,read D (fun _ _ _ => rfl)⟩
  rintro ⟨pos,fixed⟩
  obtain ⟨p,dist⟩ := rebuild_fits xs o D full
  rw [fixed] at dist
  refine ⟨p,dist,fun i j eq => ?_⟩
  by_contra ne
  have h := pos i j ne
  rw [← dist,eq] at h
  simp at h

/-- Every injective Euclidean table has at most four rows that determine
it uniquely among all such tables. The base can be prescribed. -/
theorem sparse_unique (full : ∀ i, i ∈ xs) (o : I) (h : MetricPose D) :
    ∃ rows : List I, rows.length ≤ 4 ∧
      ∀ B : I → I → ℝ, MetricPose B → (∀ a ∈ rows, ∀ i, B a i = D a i) → B = D := by
  obtain ⟨rows,size,read⟩ := sparse full o h
  refine ⟨rows,size,fun B pose agree => ?_⟩
  exact ((metric_iff_rebuild full o).mp pose).2.symm.trans (read B agree)

assert_kernel_only reads_gram
assert_kernel_only reads_four
assert_kernel_only metric_iff_rebuild
assert_kernel_only sparse_unique

end TetraStereo.Combinatorics.UniversalStereo.Atlas
