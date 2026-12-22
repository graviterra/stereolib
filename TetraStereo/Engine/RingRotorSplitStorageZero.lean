import TetraStereo.Engine.RingRotorSplitStorageResidue

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (u : Phase ι)

def cut (E : Finset ℕ) := E.sup id + 2

lemma before_cut {E : Finset ℕ} {j : ℕ} (h : j ∈ E) : j + 1 < cut E :=
  Nat.succ_lt_succ (Nat.lt_succ_of_le (show j ≤ E.sup id from Finset.le_sup (f := id) h))

lemma head_mask (E : Finset ℕ) (w : Kicks ι) :
    unpack (mask E w) = erase E (unpack w) := by
  ext n i
  by_cases h : n ∈ E <;> simp [unpack,mask,erase,h]

/-- Replacing missing frames with zero is exact for the entire retained suffix.
A deterministic offset accounts for the generally nonzero images of zero. -/
theorem zero_fill (ha : ∀ n, S.a n ≠ 0) (E : Finset ℕ) (w : Kicks ι) :
    erase E (trace S u (cut E) w) =
      trace S (level S (adjust S E (residue S u E w))) (cut E) (mask E w) := by
  let v := level S (adjust S E (residue S u E w))
  let a := feed S u (cut E) w
  let b := feed S v (cut E) (mask E w)
  funext r
  change erase E (S.positions u a) r = S.positions v b r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < cut E
    · change erase E (trace S u (cut E) w) r = trace S v (cut E) (mask E w) r
      rw [trace_head S v _ _ hr,head_mask,erase,erase,trace_head S u _ _ hr]
    cases r with
    | zero => simp [cut] at hr
    | succ n =>
      have h₁ : n ∉ E := fun h => hr (before_cut h)
      have h₂ : n+1 ∉ E := fun h => hr (by have := before_cut h; omega)
      have he : S.positions u a n = S.positions v b n := by
        simpa only [erase,if_neg h₁] using ih n (by omega)
      have hs : E ⊆ Finset.range (n+1) := fun j hj => Finset.mem_range.mpr
        (by have := before_cut hj; omega)
      have hw (j) (hj : j ∈ E) : S.positions u a j = unpack w j :=
        trace_head S u _ _ (Nat.lt_of_succ_lt (before_cut hj))
      have hz (i : ι) :
          mid S (n+1) (S.orbit v b (n+1)) i = mid S (n+1) (S.orbit u a (n+1)) i := by
        rw [expansion S v ha, expansion S u ha]
        have hv : mid S 0 v = adjust S E (residue S u E w) := mid_level S _
        rw [hv,← balance S u E _ hs _ w hw i]
        exact congrArg (fun r => scale S (n+1)*(adjust S E (residue S u E w) i + r))
          (Finset.sum_congr rfl (fun j hj => by rw [ih j (Finset.mem_range.mp hj)]))
      funext i
      rw [erase,if_neg h₂,pos_next S u ha,pos_next S v ha,he,hz]
      have hb : b (i,n+1) = a (i,n+1) := by simp [b,a,feed,mask,hr,h₂]
      rw [hb]

def patched (E : Finset ℕ) (w : Kicks ι × Kicks ι) := refresh (fun t : ι × ℕ => t.2 ∈ E) w

theorem patched_fill (ha : ∀ n, S.a n ≠ 0) (E : Finset ℕ) (w z : Kicks ι) :
    erase E (trace S u (cut E) (patched E (w,z))) =
      trace S (level S (adjust S E (residue S u E w))) (cut E) (mask E z) := by
  have h₁ : mask E (patched E (w,z)) = mask E z := by
    funext t
    by_cases ht : t.2 ∈ E <;> simp [mask,patched,refresh,ht]
  have h₂ : residue S u E (patched E (w,z)) = residue S u E w := by
    funext i
    apply congrArg (mid S 0 u i + ·)
    apply Finset.sum_congr rfl
    intro j hj
    have h : unpack (patched E (w,z)) j = unpack w j := by
      funext i
      simp [patched,refresh,unpack,hj]
    rw [h]
  rw [zero_fill S u ha,h₁,h₂]

assert_kernel_only zero_fill
assert_kernel_only patched_fill
end TetraStereo.Engine.RingSaddle.Split.Storage
