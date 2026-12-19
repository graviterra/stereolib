import TetraStereo.Combinatorics.UniversalDegree
import TetraStereo.Combinatorics.UniversalEnergyTameRoots

/-!
# An affine graph lies on one nontrivial comparison polynomial

At an isolated vertical section, at least one written comparison
vanishes there without vanishing on the entire vertical line. Restrict
each comparison to the proposed graph. The nonzero restrictions have
at most the sum of the formal degrees many roots in total. Sampling
one more distinct integer therefore forces a comparison containing
the whole line. Boolean structure and redundant identities are allowed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Polynomial

/-- Keep differences as executable expression trees, including repetitions. -/
def candidates : Formula (Fin 2) → List (Expr (Fin 2))
  | .top | .bot => []
  | .lt a b | .le a b | .eq a b => [a-b]
  | .and f g | .or f g => candidates f ++ candidates g
  | .not f => candidates f

/-- Substitute b = X and t = x + X y. -/
noncomputable def along (e : Expr (Fin 2)) (x y : ℝ) : Polynomial ℝ :=
  match e with
  | .var i => ![X,C x + X * C y] i
  | .rat q => C q
  | .add a b => along a x y + along b x y
  | .sub a b => along a x y - along b x y
  | .mul a b => along a x y * along b x y

theorem along_eval (e : Expr (Fin 2)) (x y b : ℝ) :
    (along e x y).eval b = e.eval ![b,x+b*y] := by
  induction e with
  | var i =>
    fin_cases i <;> simp [along]
    exact mul_comm y b
  | rat q => simp [along]
  | add _ _ h g | sub _ _ h g | mul _ _ h g => simp [along,h,g]

theorem along_degree (e : Expr (Fin 2)) (x y : ℝ) :
    (along e x y).natDegree ≤ e.degree := by
  induction e with
  | var i =>
    fin_cases i
    · simp [along,Expr.degree]
    change (C x + X * C y).natDegree ≤ 1
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp)))
  | rat q => simp [along,Expr.degree]
  | add _ _ h g => rw [along]; exact natDegree_add_le_of_le h g
  | sub _ _ h g => rw [along]; exact natDegree_sub_le_of_le h g
  | mul _ _ h g => rw [along]; exact natDegree_mul_le_of_le h g

private theorem missing (r : Multiset ℝ) (n : ℕ) (h : r.card ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ∉ r := by
  classical
  by_contra! cover
  have sub : (Finset.range (n+1)).image (fun k : ℕ => (k : ℝ)) ⊆ r.toFinset := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
    exact Multiset.mem_toFinset.mpr (cover k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have le := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le r).trans h)
  rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ)),Finset.card_range] at le
  omega

theorem point_index (e : Expr (Fin 2)) (x y : ℝ)
    (h : ∃ b : ℝ, e.eval ![b,x+b*y] ≠ 0) :
    ∃ k : ℕ, k ≤ e.degree ∧ e.eval ![(k:ℝ),x+(k:ℝ)*y] ≠ 0 := by
  obtain ⟨b,hb⟩ := h
  have nz : along e x y ≠ 0 := by
    intro eq
    apply hb
    rw [← along_eval,eq,eval_zero]
  obtain ⟨k,hk,miss⟩ := missing _ _ ((card_roots' _).trans (along_degree e x y))
  exact ⟨k,hk,fun eq => miss ((mem_roots nz).mpr ((along_eval e x y k).trans eq))⟩

private theorem atom_of_cut (ρ : Fin 2 → ℝ) (f : Formula (Fin 2)) (t : ℝ)
    (h : t ∈ Energy.cuts 1 ρ f) :
    ∃ e ∈ candidates f, t ∈ (UP.spec ρ (expand 1 e)).roots := by
  induction f with
  | top | bot => simp [Energy.cuts] at h
  | lt a b | le a b | eq a b => exact ⟨a-b,by simp [candidates],h⟩
  | and f g l r | or f g l r =>
    rw [Energy.cuts,Multiset.mem_add] at h
    simp only [candidates,List.mem_append,or_and_right,exists_or]
    exact h.imp l r
  | not _ ih => exact ih h

theorem vertical (f : Formula (Fin 2)) (b a : ℝ)
    (unique : ∀ t : ℝ, f.Holds ![b,t] ↔ t = a) :
    ∃ e ∈ candidates f, (∃ t : ℝ, e.eval ![b,t] ≠ 0) ∧ e.eval ![b,a] = 0 := by
  let ρ : Fin 2 → ℝ := ![b,0]
  have upd (t : ℝ) : Function.update ρ 1 t = ![b,t] := by
    funext i
    fin_cases i <;> simp [ρ]
  have cut : a ∈ Energy.cuts 1 ρ f :=
    Energy.countable_slice_subset 1 ρ (Set.countable_singleton a) isOpen_univ f
      (fun t _ => by rw [upd,unique,Set.mem_singleton_iff])
      (show a ∈ ({a} : Set ℝ) ∩ Set.univ from ⟨rfl,Set.mem_univ _⟩)
  obtain ⟨e,he,root⟩ := atom_of_cut ρ f a cut
  obtain ⟨nz,zero⟩ := mem_roots'.mp root
  have ev (t : ℝ) : (UP.spec ρ (expand 1 e)).eval t = e.eval ![b,t] := by
    rw [eval_expand,upd]
  refine ⟨e,he,?_,(ev a).symm.trans zero⟩
  by_contra! vanish
  exact nz (Polynomial.zero_of_eval_zero _ (fun t => (ev t).trans (vanish t)))

assert_kernel_only along_eval
assert_kernel_only along_degree
assert_kernel_only point_index
assert_kernel_only vertical

/-- A finite sampling bound computable from the input syntax. -/
def sampleBound (f : Formula (Fin 2)) : ℕ := ((candidates f).map Expr.degree).sum

private noncomputable def bad (x y : ℝ) : List (Expr (Fin 2)) → Multiset ℝ
  | [] => 0
  | e :: es => (along e x y).roots + bad x y es

private theorem bad_bound (x y : ℝ) (es : List (Expr (Fin 2))) :
    (bad x y es).card ≤ (es.map Expr.degree).sum := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [bad,Multiset.card_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add ((card_roots' _).trans (along_degree e x y)) ih

private theorem mem_bad (x y b : ℝ) (es : List (Expr (Fin 2))) (e : Expr (Fin 2))
    (he : e ∈ es) (hz : b ∈ (along e x y).roots) : b ∈ bad x y es := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rw [bad,Multiset.mem_add]
    rcases List.mem_cons.mp he with rfl|mem
    · exact .inl hz
    exact .inr (ih mem)

/-- It suffices that each sampled vertical section cuts out the specified
point. The representing nonzero atom then vanishes along the whole line. -/
theorem finite_envelope (f : Formula (Fin 2)) (x y : ℝ)
    (unique : ∀ k : ℕ, k ≤ sampleBound f → ∀ t : ℝ, f.Holds ![(k:ℝ),t] ↔ t = x+k*y) :
    ∃ e ∈ candidates f, (∃ b t : ℝ, e.eval ![b,t] ≠ 0) ∧
      ∀ b : ℝ, e.eval ![b,x+b*y] = 0 := by
  obtain ⟨k,hk,miss⟩ := missing _ _ (bad_bound x y (candidates f))
  obtain ⟨e,he,⟨t,nz⟩,eq⟩ := vertical f k _ (unique k hk)
  have vanish : along e x y = 0 := by
    by_contra ne
    exact miss (mem_bad _ _ _ _ e he ((mem_roots ne).mpr ((along_eval e x y k).trans eq)))
  refine ⟨e,he,⟨k,t,nz⟩,fun b => ?_⟩
  rw [← along_eval,vanish,eval_zero]

theorem envelope (f : Formula (Fin 2)) (x y : ℝ)
    (unique : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) :
    ∃ e ∈ candidates f, (∃ b t : ℝ, e.eval ![b,t] ≠ 0) ∧
      ∀ b : ℝ, e.eval ![b,x+b*y] = 0 :=
  finite_envelope f x y (fun k _ => unique k)

assert_kernel_only finite_envelope
assert_kernel_only envelope

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
