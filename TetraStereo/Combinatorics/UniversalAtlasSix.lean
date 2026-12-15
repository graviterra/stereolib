import TetraStereo.Combinatorics.UniversalAtlasBase
import TetraStereo.Combinatorics.UniversalFlipCut

/-!
# Six sites are necessary even without hand constraints

Put the labels into two triples. Squared distances are 12 within
each triple and 7 between triples. Removing any label leaves a
triangular bipyramid of circumradius 2 at its equator and poles
at heights ±√3. For all six labels the balanced quadratic form
is −18, impossible in any real inner product space.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Six

open HexagonStrip Universal.Flip
open scoped InnerProductSpace

abbrev Label := Fin 3 ⊕ Fin 3

noncomputable section

def D : Label → Label → ℝ
  | .inl i, .inl j | .inr i, .inr j => if i = j then 0 else 12
  | _, _ => 7

def weight : Label → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem balanced : ∑ i, weight i = 0 := by
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,weight]

theorem negative : form D weight = -18 := by
  norm_num [form,Fintype.sum_sum_type,Fin.sum_univ_succ,weight,D,
    show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide]

theorem no_embedding {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : Label → X) : ¬ ∀ i j, ‖p i-p j‖^2 = D i j := by
  intro fit
  have hd : (fun i j => ‖p i-p j‖^2) = D := funext fun i => funext (fit i)
  have h := psd_sq_dist p weight balanced
  rw [hd,negative] at h
  norm_num at h

def triangle : Fin 3 → V :=
  ![!₂[2,0,0],!₂[-1,Real.sqrt 3,0],!₂[-1,-Real.sqrt 3,0]]

def pole (b : Bool) : V := !₂[0,0,if b then Real.sqrt 3 else -Real.sqrt 3]

private theorem distance (x y : V) : ‖x-y‖^2 =
    (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

private theorem third (x y z : ℝ) : ![x,y,z] (2:Fin 3) = z := rfl

theorem equator (i j : Fin 3) :
    ‖triangle i - triangle j‖^2 = if i = j then 0 else 12 := by
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [distance]
  fin_cases i <;> fin_cases j <;> norm_num [triangle,third] <;> linarith only [root]

theorem poles (b c : Bool) :
    ‖pole b - pole c‖^2 = if b = c then 0 else 12 := by
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [distance]
  cases b <;> cases c <;> norm_num [pole,third] <;> linarith only [root]

theorem mixed (i : Fin 3) (b : Bool) : ‖triangle i - pole b‖^2 = 7 := by
  rw [distance]
  fin_cases i <;> cases b <;> norm_num [triangle,pole,third]

private def bit (omitIndex i : Fin 3) := decide (i = omitIndex+1)

private theorem separate : ∀ m i j : Fin 3, i ≠ m → j ≠ m → (bit m i = bit m j ↔ i = j) := by
  decide

def placement : Label → Label → V
  | .inl m => Sum.elim (fun i => pole (bit m i)) triangle
  | .inr m => Sum.elim triangle (fun i => pole (bit m i))

theorem omit_one (m i j : Label) (hi : i ≠ m) (hj : j ≠ m) :
    ‖placement m i - placement m j‖^2 = D i j := by
  cases m <;> cases i <;> cases j <;>
    simp only [placement,Sum.elim_inl,Sum.elim_inr,D,equator,mixed,poles,
      ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  · simp only [separate _ _ _ hi hj]
  · rw [norm_sub_rev,mixed]
  · rw [norm_sub_rev,mixed]
  simp only [separate _ _ _ hi hj]

theorem on_iff (xs : List Label) : On D [] xs ↔ ¬ ∀ i, i ∈ xs := by
  constructor
  · rintro ⟨q,h,_,_⟩ full
    exact no_embedding q (fun i j => h i (full i) j (full j))
  intro missing
  obtain ⟨m,hm⟩ := not_forall.mp missing
  have d : TableOn D (placement m) xs :=
    fun i hi j hj => omit_one m i j (fun e => hm (e ▸ hi)) (fun e => hm (e ▸ hj))
  refine ⟨placement m,d,?_,by simp⟩
  intro i hi j hj eq
  have h := d i hi j hj
  rw [eq,sub_self,norm_zero] at h
  cases i <;> cases j
  all_goals norm_num [D] at h
  all_goals exact congrArg _ h

theorem five (xs : List Label) (h : xs.length ≤ 5) : On D [] xs := by
  apply (on_iff xs).mpr
  intro full
  have all : xs.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => List.mem_toFinset.mpr (full i))
  have bad := (List.toFinset_card_le xs).trans h
  rw [all] at bad
  norm_num [Label] at bad

theorem sharp : AtMost D [] 5 ∧ ¬ Global D [] :=
  ⟨five,fun ⟨q,h,_⟩ => no_embedding q h⟩

assert_kernel_only negative
assert_kernel_only no_embedding
assert_kernel_only omit_one
assert_kernel_only on_iff
assert_kernel_only five
assert_kernel_only sharp

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Six
