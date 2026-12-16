import TetraStereo.Combinatorics.UniversalRecoverMoments

/-! # Simultaneous color normalization and a shared damaged ring at radius 30 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset

variable {p n : ℕ} [NeZero n] {x : ℕ → Bool} {w : ZMod n → Bool}

def Close (x : ℕ → Bool) (w : ZMod n → Bool) (e : ℕ) :=
  (univ.filter fun i => Defect.register n x i ≠ w i).card ≤ e

private theorem both_labels {α : Type*} (s : Finset α) (f : α → Bool) :
    (s.filter fun i => f i = true).card + (s.filter fun i => (!f i) = true).card = s.card := by
  simpa using card_filter_add_card_filter_not (s := s) (fun i => f i = true)

theorem complement_word (hx : Word p x) : Word p (fun i => !x i) := by
  have total : weight p x + weight p (fun i => !x i) = p := by
    simpa only [weight,card_range] using both_labels (range p) x
  have bounds := hx.2
  exact ⟨fun i => congrArg Bool.not (hx.1 i),by omega,by omega⟩

theorem complement_traffic (w : ZMod n → Bool) :
    traffic (fun i => !w i) = traffic w := by
  apply traffic_iff.mpr
  funext t
  simp [spread]

theorem complement_close {e : ℕ} (h : Close x w e) :
    Close (fun i => !x i) (fun i => !w i) e := by
  simpa [Close,Defect.register] using h

/-- The sign convention is chosen on the observed ring. The same swap
on the unknown word preserves the original error budget. -/
theorem normalize {e : ℕ} (hx : Word p x) (h : Close x w e) :
    ∃ y, ∃ v : ZMod n → Bool, Word p y ∧ Close y v e ∧ traffic v = traffic w ∧ 2 * upCount v ≤ n := by
  by_cases ok : 2 * upCount w ≤ n
  · exact ⟨x,w,hx,h,rfl,ok⟩
  have total : upCount w + upCount (fun i => !w i) = n := by
    simpa only [upCount,card_univ,ZMod.card] using both_labels univ w
  exact ⟨_,_,complement_word hx,complement_close h,complement_traffic w,by omega⟩

theorem close_register (x z : ℕ → Bool) (e : ℕ) :
    Close x (Defect.register n z) e ↔ mismatch n x z ≤ e := by
  have dist : (univ.filter fun i => Defect.register n x i ≠ Defect.register n z i).card =
      mismatch n x z := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.val_lt,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => ZMod.val_injective n h
    intro i hi
    obtain ⟨r,b⟩ := mem_filter.mp hi
    have v : (i : ZMod n).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp r)]
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [Defect.register,v] using b⟩,v⟩
  rw [Close,dist]

theorem overlap_30 :
    ∃ x y, ∃ w : ZMod 210 → Bool, PrimeWord 210 5 x ∧ PrimeWord 210 7 y ∧
      Close x w 30 ∧ Close y w 30 := by
  obtain ⟨x,y,z,hx,hy,a,b⟩ := (ambiguity_iff (n := 210) (p := 5) (q := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) 30 30).mpr (by decide)
  exact ⟨x,y,Defect.register 210 z,⟨by decide,by decide,hx⟩,⟨by decide,by decide,hy⟩,
    (close_register x z 30).mpr a,(close_register y z 30).mpr b⟩

assert_kernel_only complement_word
assert_kernel_only complement_traffic
assert_kernel_only complement_close
assert_kernel_only normalize
assert_kernel_only close_register
assert_kernel_only overlap_30
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
