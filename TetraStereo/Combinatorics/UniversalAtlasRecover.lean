import TetraStereo.Combinatorics.UniversalAtlasMenger
import TetraStereo.Combinatorics.UniversalAtlasRead

/-!
# One base row and three pivot rows determine the complete table

Agreement only on the Gram diagonal and the selected rows suffices.
The remaining entries of the input may be arbitrary, even asymmetric.
Each positive pivot leaves a realizable Gram matrix in one dimension
less. A residual with no positive diagonal vanishes.

Separately, recovery on arbitrary input always constructs a Gram
matrix, since every selected term is a positive rank-one contribution.
Agreement with the given distances is a different condition.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} {G K D : I → I → ℝ} {a : I} {xs : List I} {k : ℕ}

private theorem pivot_pos (ha : pivot xs K = some a) : 0 < K a a := by
  unfold pivot at ha
  have pos := List.find?_some ha
  exact of_decide_eq_true pos

private theorem pivot_agrees (xs : List I) (diag : ∀ i, K i i = G i i) :
    pivot xs K = pivot xs G := by
  simp only [pivot,diag]

private theorem recover_some (step : pivot xs K = some a) (i j : I) :
    recover xs K (k+1) i j = term K a i j + recover xs (reduce K a) k i j := by
  rw [recover,step]

private theorem recover_none (stop : pivot xs K = none) (i j : I) :
    recover xs K (k+1) i j = 0 := by
  rw [recover,stop]

/-- A Gram recovery uses at most one row per dimension in addition to
the diagonal. The row list depends only on the true Gram matrix. -/
theorem sparse_gram (full : ∀ i, i ∈ xs) (sym : ∀ i j, G i j = G j i)
    (h : FitsGram G k xs) :
    ∃ rows : List I, rows.length ≤ k ∧
      ∀ K : I → I → ℝ, (∀ i, K i i = G i i) →
        (∀ a ∈ rows, ∀ i, K a i = G a i) → recover xs K k = G := by
  induction k generalizing G with
  | zero =>
    refine ⟨[],le_rfl,fun K _ _ => ?_⟩
    funext i j
    exact (gram_zero_iff.mp h i (full i) j (full j)).symm
  | succ k ih =>
    cases action : pivot xs G with
    | none =>
      refine ⟨[],Nat.zero_le _,fun K diag _ => ?_⟩
      have miss : ∀ i, ¬ 0 < G i i := by
        intro i pos
        exact List.find?_eq_none.mp action i (full i) (decide_eq_true pos)
      funext i j
      rw [recover_none ((pivot_agrees xs diag).trans action)]
      exact (no_positive h (full i) (full j) (miss i)).symm
    | some a =>
      have wide : FitsGram G (k+1) (a::xs) := by
        obtain ⟨p,hp⟩ := h
        exact ⟨p,fun i _ j _ => hp i (full i) j (full j)⟩
      obtain ⟨rows,size,read⟩ :=
        ih (residual_symm sym a) (step_down wide (pivot_pos action))
      refine ⟨a::rows,Nat.succ_le_succ size,fun K diag hold => ?_⟩
      have row := hold a List.mem_cons_self
      have piece (i j) : term K a i j = G i a * G a j / G a a := by
        rw [term,row,row,row,sym a i]
      have next (i j : I) (eq : K i j = G i j) : reduce K a i j = residual G a i j := by
        rw [reduce,eq,piece,residual]
      have restored := read (reduce K a) (fun i => next i i (diag i))
        (fun b hb i => next b i (hold b (List.mem_cons_of_mem _ hb) i))
      funext i j
      rw [recover_some ((pivot_agrees xs diag).trans action),piece,restored,residual]
      ring

theorem sparse [DecidableEq I] (full : ∀ i, i ∈ xs) (o : I) (h : MetricPose D) :
    ∃ anchors : List I, anchors.length ≤ 4 ∧
      ∀ B : I → I → ℝ, (∀ a ∈ anchors, ∀ i, B a i = D a i) → rebuild xs o B = D := by
  obtain ⟨d,g⟩ := (metric_iff o full).mp h
  obtain ⟨rows,size,read⟩ := sparse_gram full (d.sym_anchor o) g
  refine ⟨o::rows,Nat.succ_le_succ size,fun B hold => ?_⟩
  have base := hold o List.mem_cons_self
  have diag (i) : seed B o i i = anchored D o i i := by
    rw [seed,if_pos rfl,base,anchored,d.diag,d.sym o i]
    ring
  have row (a) (ha : a ∈ rows) (i) : seed B o a i = anchored D o a i := by
    by_cases e : a = i
    · subst i
      exact diag a
    rw [seed,if_neg e,base,base,hold a (List.mem_cons_of_mem _ ha),anchored,d.sym o a,d.sym o i]
  rw [rebuild,read _ diag row]
  funext i j
  simp only [distances,anchored,d.diag]
  ring

/-- Even for an arbitrary input, the output has an explicit Euclidean
realization. The pivot row supplies the new coordinate. -/
theorem recover_fits (xs : List I) (K : I → I → ℝ) (k : ℕ) (ys : List I) :
    FitsGram (recover xs K k) k ys := by
  induction k generalizing K with
  | zero => exact zero_gram (fun _ _ _ _ => rfl)
  | succ k ih =>
    cases action : pivot xs K with
    | none => exact zero_gram (fun i _ j _ => recover_none action i j)
    | some a =>
      obtain ⟨p,hp⟩ := ih (reduce K a)
      let c (i) := K a i / Real.sqrt (K a a)
      let v (i) : EuclideanSpace ℝ (Fin (k+1)) :=
        WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (k+1) => ℝ) (c i) (fun t => p i t))
      refine ⟨v,fun i hi j hj => ?_⟩
      have split : ⟪v i,v j⟫_ℝ = c i * c j + ⟪p i,p j⟫_ℝ := by
        simp [v,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
      rw [split,hp i hi j hj,recover_some action,term]
      unfold c
      rw [div_mul_div_comm,← sq,
        Real.sq_sqrt (pivot_pos action).le]

theorem recover_symm (xs : List I) (K : I → I → ℝ) (k : ℕ) (i j : I) :
    recover xs K k i j = recover xs K k j i := by
  obtain ⟨p,hp⟩ := recover_fits xs K k [i,j]
  rw [← hp i (by simp) j (by simp),← hp j (by simp) i (by simp),real_inner_comm]

theorem rebuild_fits [DecidableEq I] (xs : List I) (o : I) (B : I → I → ℝ)
    (full : ∀ i, i ∈ xs) :
    ∃ p : I → V, ∀ i j, ‖p i-p j‖^2 = rebuild xs o B i j := by
  obtain ⟨p,hp⟩ := recover_fits xs (seed B o) 3 xs
  refine ⟨p,fun i j => ?_⟩
  have ip (x y) := hp x (full x) y (full y)
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ip,ip,ip,rebuild,distances]
  ring

assert_kernel_only sparse_gram
assert_kernel_only sparse
assert_kernel_only recover_fits
assert_kernel_only recover_symm
assert_kernel_only rebuild_fits

end TetraStereo.Combinatorics.UniversalStereo.Atlas
