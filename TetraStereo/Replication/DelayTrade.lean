import TetraStereo.Replication.DelayCover
import TetraStereo.Replication.DelayRational
import TetraStereo.Replication.DelayIntegral

/-!
# The integer partition criterion

A balanced list is witnessed by at most n distinct words. With suitable
integer repetitions their concatenation uses every position the same
positive number of times.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset Fiber
universe u v
variable {n : ℕ}

def Trade (D : Finset (Fin n → ℕ)) : Prop :=
  ∃ s : Finset D, s.card ≤ n ∧ ∃ (b : D → ℕ) (m : ℕ), 0 < m ∧
    ∀ j, ∑ w ∈ s, w.val j * b w = m

theorem trade_iff (hn : 0 < n) (D : Finset (Fin n → ℕ))
    (hd : ∀ w ∈ D, 0 < ∑ j, w j) : Trade D ↔ Balanced D := by
  constructor
  · rintro ⟨s,_,b,m,hm,all⟩
    by_contra h
    obtain ⟨a,_,pos,neg⟩ := (balance_iff hn D hd).mp h
    have total : (∑ j, a j) * (m : ℝ) =
        ∑ w ∈ s, (∑ j, a j * (w.val j : ℝ)) * b w := by
      simp only [sum_mul]
      rw [sum_comm (s := s)]
      apply sum_congr rfl
      intro j _
      rw [← all j,Nat.cast_sum,mul_sum]
      simp only [Nat.cast_mul,mul_assoc]
    have high := mul_pos pos (show (0 : ℝ) < m by exact_mod_cast hm)
    rw [total] at high
    exact high.not_ge (sum_nonpos fun w _ => mul_nonpos_of_nonpos_of_nonneg
      (neg _ w.property) (Nat.cast_nonneg _))
  · rintro ⟨p,hp,e⟩
    let col := fun (j : Fin n) (w : D) => (w.val j : ℝ)
    let a := fun w : D => p w * ((n : ℝ) / ∑ j, (w.val j : ℝ))
    have nn : 0 ≤ a := fun w => mul_nonneg (hp.1 w)
      (div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    obtain ⟨s,x,c,hx,_,eq⟩ := sparse col a nn
    have row (j) : ∑ w ∈ s, col j w * x w = 1 := by
      refine (eq j).trans (Eq.trans ?_ (congrFun e j))
      apply sum_congr rfl
      intro w _
      unfold col a rescale
      ring
    obtain ⟨r,hr,h⟩ := rational_solution s (fun j w => w.val j) x hx row
    exact ⟨s,by simpa using c,integer_solution s _ r hr h⟩

variable {I : Type u} [Fintype I] (G : Graph I)

/-- Integer words suffice on both sides of the cover test. -/
theorem unrestricted_iff (f : I → ℕ) (hf : Cheapest G f)
    (cost : (∑ i, paths G f i) = n+1) (hn : 0 < n) :
    (∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths G f i) ≤ ∑ j, w j) ↔
      ∀ D ∈ covers G n, ∃ i, Trade (D i) := by
  classical
  rw [(path_test G f hf cost hn).2.2]
  apply forall_congr'
  intro D
  apply forall_congr'
  intro h
  apply exists_congr
  intro i
  apply (trade_iff hn _ ?_).symm
  intro w hw
  have sub := Fintype.mem_piFinset.mp (mem_filter.mp h).1 i
  exact (mem_filter.mp (mem_powerset.mp sub hw)).2.1

#print axioms trade_iff
#print axioms unrestricted_iff
end Replication.GraphMargin.DelayCover
