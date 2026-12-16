import TetraStereo.Combinatorics.FourLawPMirror

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Witness

def weighted (z : ZMod n → ℤ) (i j : ℕ) (L : List (ZMod n × Unit)) :=
  ∑ a, z a ^ i * z (a+1) ^ j * (L.map (fun t => z (a+t.1))).prod

def recurrence (z A B : ZMod n → ℤ) :=
  ∀ t a, z (a+t) = A t * z a + B t * z (a+1)

theorem expand {z A B : ZMod n → ℤ} (h : recurrence z A B) (i j : ℕ)
    (t : ZMod n × Unit) (L : List (ZMod n × Unit)) :
    weighted z i j (t::L) =
    A t.1 * weighted z (i+1) j L + B t.1 * weighted z i (j+1) L := by
  unfold weighted
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [List.map_cons,List.prod_cons,h t.1 a,pow_succ,pow_succ]
  ring

def data (z : ZMod n → ℤ) (a : ZMod n) (_ : Unit) : ℂ := z a

omit [NeZero n] in
theorem data_rat (z : ZMod n → ℤ) : Rational (data z) :=
  fun a _ => ⟨z a,by simp [data]⟩

theorem cast_weight (z : ZMod n → ℤ) (L : List (ZMod n × Unit)) :
    (weighted z 0 0 L : ℂ) = ∑ a, (L.map (fun t => data z (a+t.1) t.2)).prod := by
  simp [weighted,data,Int.cast_sum,Int.cast_list_prod,List.map_map,Function.comp_def]

/-- A common second-order recurrence reduces every translated product
to moments of just two adjacent coordinates. -/
theorem from_adjacent {z w A B : ZMod n → ℤ} {k : ℕ}
    (hz : recurrence z A B) (hw : recurrence w A B)
    (same : ∀ i j : Fin (k+1), i.val+j.val ≤ k →
      weighted z i j [] = weighted w i j []) :
    Deck k (data z) (data w) := by
  have gen (L : List (ZMod n × Unit)) (i j : ℕ) (h : i+j+L.length ≤ k) :
      weighted z i j L = weighted w i j L := by
    induction L generalizing i j with
    | nil => exact same ⟨i,by omega⟩ ⟨j,by omega⟩ (by simp;omega)
    | cons t L ih =>
      rw [List.length_cons] at h
      rw [expand hz,expand hw,ih (i+1) j (by omega),ih i (j+1) (by omega)]
  intro L hl
  rw [← cast_weight,← cast_weight,gen L 0 0 (by omega)]

omit [NeZero n] in
theorem data_diff {z w : ZMod n → ℤ} (bad : ∀ a, ∃ i, w i ≠ z (a+i)) :
    ¬ ∃ a, data w = fun u => data z (a+u) := by
  rintro ⟨a,h⟩
  obtain ⟨i,hi⟩ := bad a
  have e := congrFun (congrFun h i) ()
  exact hi (Int.cast_injective (α := ℂ) e)

assert_kernel_only from_adjacent

end Witness

end Spectral

end Law

end
end TetraStereo.Four
