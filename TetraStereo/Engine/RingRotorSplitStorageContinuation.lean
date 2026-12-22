import TetraStereo.Engine.RingRotorSplitStorageTranslate

/-! # Equal final prefix levels give exactly the same continuation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} {S : Schedule ι}

lemma level_match (ha : ∀ n, S.a n ≠ 0) (u v : Phase ι) (m : ℕ) (w z : Kicks ι)
    (he : mid S 0 v - mid S 0 u =
      ∑ j ∈ Finset.range m, (term S j (unpack w j) - term S j (unpack z j)))
    (hw : ∀ n ≥ m, unpack w n = unpack z n) :
    ∀ n ≥ m, trace S u (m+1) w n = trace S v (m+1) z n := by
  let a := feed S u (m+1) w
  let b := feed S v (m+1) z
  have hd (i : ι) :
      mid S 0 v i - mid S 0 u i = ∑ j ∈ Finset.range m,
        (term S j (S.positions u a j) i - term S j (S.positions v b j) i) := by
    have h : mid S 0 v i - mid S 0 u i = ∑ j ∈ Finset.range m,
        (term S j (unpack w j) i - term S j (unpack z j) i) := by
      simpa only [Pi.sub_apply,Finset.sum_apply] using congrFun he i
    rw [h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m+1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hj)
    change _ = term S j (trace S u _ w j) i - term S j (trace S v _ z j) i
    rw [trace_head S u _ _ hj',trace_head S v _ _ hj']
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases hn.eq_or_lt with rfl|hn'
    · rw [trace_head S u _ _ (Nat.lt_succ_self m),trace_head S v _ _ (Nat.lt_succ_self m)]
      exact hw _ le_rfl
    cases n with
    | zero => omega
    | succ n =>
      have hh := ih n (by omega) (by omega)
      have hx (i : ι) :
          mid S (n+1) (S.orbit u a (n+1)) i = mid S (n+1) (S.orbit v b (n+1)) i := by
        rw [expansion S u ha,expansion S v ha]
        apply congrArg
        have hd' := hd i
        rw [Finset.sum_subset (Finset.range_mono (show m ≤ n+1 by omega))
          (fun j hj hj' => by
            have he' : S.positions u a j = S.positions v b j :=
              ih j (Finset.mem_range.mp hj) (le_of_not_gt (mt Finset.mem_range.mpr hj'))
            rw [he',sub_self])] at hd'
        rw [Finset.sum_sub_distrib] at hd'
        linarith
      have hb (i : ι) : a (i,n+1) = b (i,n+1) := by
        have hg : w (i,n+1) = z (i,n+1) := congrFun (hw _ hn) i
        simp [a,b,feed,show ¬ n+1 < m+1 by omega,hg]
      change S.positions u a n = S.positions v b n at hh
      change S.positions u a (n+1) = S.positions v b (n+1)
      funext i
      rw [pos_next S u ha,pos_next S v ha,hh,hx,hb]

assert_kernel_only level_match
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
