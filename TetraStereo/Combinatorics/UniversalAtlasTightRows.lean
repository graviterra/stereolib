import TetraStereo.Combinatorics.UniversalAtlasTight

/-!
# A rational table that no three rows can identify

Rows are complete squared-distance vectors. The labels of later
queries may depend on all earlier responses. The lower bound applies
to exact reconstruction in this row-query model.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Tight

variable {a b c x y : Label}

theorem agrees (hx : x ∉ [a,b,c]) (i : Label) (hi : i ∈ [a,b,c]) :
    split a b c x i = D i := by
  have ne : i ≠ x := fun e => hx (e ▸ hi)
  have z : f a b c i = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [f]
  funext j
  simp [split,ne,correction,z]

theorem split_pose (hx : x ∉ [a,b,c]) : MetricPose (liftQ (split a b c x)) := by
  refine ⟨moved a b c x,split_table a b c x,fun i j eq => ?_⟩
  have r (t) : ‖moved a b c x a - moved a b c x t‖^2 = (D a t:ℝ) := by
    rw [split_table,liftQ,agrees hx a List.mem_cons_self]
  apply profile a
  apply Rat.cast_injective (α := ℝ)
  rw [← r,← r,eq]

private theorem off_plane (hx : x ∉ [a,b,c]) : f a b c x ≠ 0 := by
  have diff (i : Label) (hi : i ∈ [a,b,c]) : t x - t i ≠ 0 := by
    intro z
    have e : (x.val:ℚ) = i.val := sub_eq_zero.mp z
    have eq : x = i := Fin.ext (by exact_mod_cast e)
    exact hx (eq.symm ▸ hi)
  exact mul_ne_zero (mul_ne_zero (diff a (by simp)) (diff b (by simp))) (diff c (by simp))

theorem differs (hx : x ∉ [a,b,c]) (hy : y ∉ [a,b,c]) (ne : x ≠ y) :
    split a b c x ≠ D := by
  have nz : correction a b c x y ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (off_plane hx)) (off_plane hy))
      (positive a b c).ne'
  intro eq
  have e := congrFun (congrFun eq x) y
  simp [split,ne.symm,nz] at e

private theorem missing (xs : List Label) (short : xs.length < 5) :
    ∃ x : Label, x ∉ xs := by
  have h : xs.toFinset.card < (Finset.univ : Finset Label).card := by
    simpa [Label] using lt_of_le_of_lt (List.toFinset_card_le xs) short
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨x,by simpa using hx⟩

theorem three (a b c : Label) :
    ∃ B : Label → Label → ℚ, MetricPose (liftQ B) ∧ B ≠ D ∧
      ∀ i ∈ [a,b,c], B i = D i := by
  obtain ⟨x,hx⟩ := missing [a,b,c] (by simp)
  obtain ⟨y,hy⟩ := missing [x,a,b,c] (by simp)
  have off : y ∉ [a,b,c] := fun mem => hy (List.mem_cons_of_mem _ mem)
  have ne : x ≠ y := fun eq => hy (by rw [eq]; exact List.mem_cons_self)
  exact ⟨split a b c x,split_pose hx,differs hx off ne,agrees hx⟩

theorem at_most_three (rows : List Label) (short : rows.length ≤ 3) :
    ∃ B : Label → Label → ℚ, MetricPose (liftQ B) ∧ B ≠ D ∧
      ∀ i ∈ rows, B i = D i := by
  have cover : ∃ a b c : Label, ∀ i ∈ rows, i ∈ [a,b,c] := by
    match rows with
    | [] => exact ⟨0,0,0,by simp⟩
    | [a] => exact ⟨a,a,a,by simp⟩
    | [a,b] => exact ⟨a,b,b,by simp⟩
    | [a,b,c] => exact ⟨a,b,c,fun _ h => h⟩
    | _::_::_::_::_ => simp at short; omega
  obtain ⟨a,b,c,sub⟩ := cover
  obtain ⟨B,m,ne,r⟩ := three a b c
  exact ⟨B,m,ne,fun i hi => r i (sub i hi)⟩

abbrev Row := Label → ℚ
abbrev Table := Label → Row

/-- Deterministic three-query policies, including repetitions or padding.
The functions need not be computable. -/
def policy (a : Label) (b : Row → Label) (c : Row → Row → Label)
    (out : Row → Row → Row → Table) (B : Table) : Table :=
  let r := B a
  let s := B (b r)
  out r s (B (c r s))

theorem no_policy (a : Label) (b : Row → Label) (c : Row → Row → Label)
    (out : Row → Row → Row → Table) :
    ¬ ∀ B : Table, MetricPose (liftQ B) → policy a b c out B = B := by
  intro all
  obtain ⟨B,m,ne,r⟩ := three a (b (D a)) (c (D a) (D (b (D a))))
  apply ne
  rw [← all B m,← all D pose]
  unfold policy
  simp only [r a (by simp),r (b (D a)) (by simp),r (c (D a) (D (b (D a)))) (by simp)]

assert_kernel_only pose
assert_kernel_only three
assert_kernel_only at_most_three
assert_kernel_only no_policy

end TetraStereo.Combinatorics.UniversalStereo.Atlas.Tight
