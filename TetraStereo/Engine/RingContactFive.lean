import TetraStereo.Engine.RingContactOdd

/-!
# The median rule for any five ordered values

After measuring the mean, ask for the mass on {1,3}, then the mass
on {0,3} or {1,4}. Only the last question changes. These are abstract
subset queries. RingContactMedian uses actual model channels instead.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactFive
open RingContactOdd
abbrev W := V 5

@[local simp] private theorem s3 : (2 : Fin 3).succ = 3 := rfl
@[local simp] private theorem s4 : (3 : Fin 4).succ = 4 := rfl
@[local simp] private theorem s3b : (2 : Fin 4).succ = 3 := rfl

def common (p : W) := p 1 + p 3
def lastQuery (t : W) (q : ℝ) (p : W) :=
  if q ≤ t 2 then p 0 + p 3 else p 1 + p 4

/-- Once both inner coordinates of either forbidden pair are occupied,
no other coordinate can be present. -/
theorem forbid {p t : W} (ht : StrictMono t) (hp : Prob p) (s : Small p)
    (m : 0 < p 2) : (0 < p 3 → t 2 < meter t p) ∧ (0 < p 1 → meter t p < t 2) := by
  have hz (i j : Fin 5) (hi : 0 < p i) (a : i ≠ 2) (b : j ≠ 2) (c : i ≠ j) : p j = 0 :=
    le_antisymm (le_of_not_gt (s 2 i j (Ne.symm a) (Ne.symm b) c m hi)) (hp.1 j)
  have norm := hp.2
  simp only [meter,Fin.sum_univ_succ] at norm ⊢
  constructor
  · intro h
    have step := ht (show (2 : Fin 5) < 3 by decide)
    norm_num [hz 3 0 h (by decide) (by decide) (by decide),
      hz 3 1 h (by decide) (by decide) (by decide),
      hz 3 4 h (by decide) (by decide) (by decide)] at norm ⊢
    linarith only [mul_lt_mul_of_pos_right step h,congrArg (t 2 * ·) norm]
  · intro h
    have step := ht (show (1 : Fin 5) < 2 by decide)
    norm_num [hz 1 0 h (by decide) (by decide) (by decide),
      hz 1 3 h (by decide) (by decide) (by decide),
      hz 1 4 h (by decide) (by decide) (by decide)] at norm ⊢
    linarith only [mul_lt_mul_of_pos_right step h,congrArg (t 2 * ·) norm]

private theorem direction {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (e : a*x = b*y) :
    (x < 0 ∧ y < 0) ∨ (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y) := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact Or.inl ⟨h,neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg ha h) hb.le⟩
  · rw [h, mul_zero] at e
    exact Or.inr (Or.inl ⟨h,(mul_eq_zero.mp e.symm).resolve_left hb.ne'⟩)
  · exact Or.inr (Or.inr ⟨h,pos_of_mul_pos_right (e ▸ mul_pos ha h) hb.le⟩)

/-- The competitor r is an arbitrary probability vector. -/
theorem recover {t p r : W} (ht : StrictMono t) (hp : Prob p) (hr : Prob r)
    (s : Small p) (firstEq : meter t r = meter t p) (commonEq : common r = common p)
    (lastEq : lastQuery t (meter t p) r = lastQuery t (meter t p) p) : r = p := by
  let v := r - p
  have total : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
    have z := hp.2
    have u := hr.2
    norm_num [Fin.sum_univ_succ] at z u
    simp only [v,Pi.sub_apply]
    linarith
  have av : t 0 * v 0 + t 1 * v 1 + t 2 * v 2 + t 3 * v 3 + t 4 * v 4 = 0 := by
    norm_num [meter,Fin.sum_univ_succ] at firstEq
    simp only [v,Pi.sub_apply]
    linarith only [firstEq]
  have g : v 1 + v 3 = 0 := by
    unfold common at commonEq
    simp only [v,Pi.sub_apply]
    linarith only [commonEq]
  have middle : v 2 = -(v 0 + v 4) := by linarith only [g,total]
  have neg (i : Fin 5) (h : v i < 0) : 0 < p i := (hr.1 i).trans_lt (sub_neg.mp h)
  have done (a : v 0 = 0) (b : v 4 = 0) (c : v 1 = 0) : r = p := by
    have d : v 2 = 0 := by linarith only [middle,a,b]
    have e : v 3 = 0 := by linarith only [g,c]
    apply sub_eq_zero.mp
    change v = 0
    funext i
    fin_cases i <;> assumption
  have l := sub_pos.mpr (ht (show (0 : Fin 5) < 2 by decide))
  have u := sub_pos.mpr (ht (show (2 : Fin 5) < 4 by decide))
  have j := sub_pos.mpr (ht (show (1 : Fin 5) < 3 by decide))
  unfold lastQuery at lastEq
  split at lastEq
  · rename_i branch
    have eq : v 0 + v 3 = 0 := by
      simp only [v,Pi.sub_apply]
      linarith only [lastEq]
    have h : (t 2 - t 0 + (t 3 - t 1)) * v 0 = (t 4 - t 2) * v 4 := by
      rw [middle, show v 1 = v 0 by linarith only [g,eq],
        show v 3 = -v 0 by linarith only [eq]] at av
      linarith only [av]
    rcases direction (add_pos l j) u h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact (s 0 1 4 (by decide) (by decide) (by decide) (neg 0 a)
        (neg 1 (by linarith only [eq,g,a])) (neg 4 b)).elim
    · exact done a b (by linarith only [eq,g,a])
    · exact (branch.not_gt ((forbid ht hp s (neg 2 (by linarith only [middle,a,b]))).1
        (neg 3 (by linarith only [eq,a])))).elim
  · rename_i branch
    have eq : v 1 + v 4 = 0 := by
      simp only [v,Pi.sub_apply]
      linarith only [lastEq]
    have h : (t 2 - t 0) * v 0 = (t 4 - t 2 + (t 3 - t 1)) * v 4 := by
      rw [middle, show v 1 = -v 4 by linarith only [eq],
        show v 3 = v 4 by linarith only [eq,g]] at av
      linarith only [av]
    rcases direction l (add_pos u j) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact (s 0 3 4 (by decide) (by decide) (by decide) (neg 0 a)
        (neg 3 (by linarith only [eq,g,b])) (neg 4 b)).elim
    · exact done a b (by linarith only [eq,b])
    · exact (branch ((forbid ht hp s (neg 2 (by linarith only [middle,a,b]))).2
        (neg 1 (by linarith only [eq,b]))).le).elim

assert_kernel_only forbid
assert_kernel_only recover
end TetraStereo.Engine.RingContactFive
end
