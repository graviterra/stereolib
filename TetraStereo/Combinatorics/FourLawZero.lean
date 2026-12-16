import TetraStereo.Combinatorics.FourLawEnergy

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

theorem vanishes (f : Scalar n) :
    energy w v k f = 0 ↔ ∀ xs : List (ZMod n), xs.length ≤ k →
      delta w v (fun x => f x * product xs x) = 0 := by
  induction k generalizing f with
  | zero =>
    rw [base,sq_eq_zero_iff]
    constructor
    · intro h xs l
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs; simpa only [nil_prod,mul_one] using h
    intro h
    simpa only [nil_prod,mul_one] using h [] le_rfl
  | succ k ih =>
    have a (i : ZMod n) (xs : List (ZMod n)) :
        (fun x => f x * product (i::xs) x) = fun x => mark i f x * product xs x := by
      funext x
      rw [cons_prod,mark]
      ring
    rw [split_zero]
    constructor
    · rintro ⟨g,t⟩ xs l
      cases xs with
      | nil => exact (ih f).mp g [] (Nat.zero_le k)
      | cons i xs => rw [a]; exact (ih _).mp (t i) xs (Nat.le_of_succ_le_succ l)
    intro h
    refine ⟨(ih _).mpr fun xs l => h xs (by omega),fun i => (ih _).mpr fun xs l => ?_⟩
    rw [← a]
    exact h _ (Nat.succ_le_succ l)

theorem has_frame (n : ℕ) [NeZero n] : (0:ℝ) < (frames n).card := by
  have h : 0 < (frames n).card :=
    card_pos.mpr ⟨(1,0,false),mem_product.mpr ⟨(mem_generators _).mpr ⟨1,rfl⟩,by simp⟩⟩
  exact_mod_cast h

theorem stable_sum {f : Scalar n} (s : Stable f) (x : ZMod n → Bool) :
    ∑ r ∈ frames n, f (view x r) = (frames n).card * f x := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  rintro ⟨d,a,b⟩ h
  obtain ⟨u,rfl⟩ := (mem_generators _).mp (mem_product.mp h).1
  cases b <;> simp [view,s.blind,s.affine]

theorem all_terms (h : ∀ xs : List (ZMod n), xs.length ≤ k → delta w v (product xs) = 0)
    {f : Scalar n} (hf : Expansion k f) : delta w v f = 0 := by
  induction hf with
  | term c xs l => rw [dmul,h xs l,mul_zero]
  | add _ _ a b => rw [dadd,a,b,add_zero]
  | sub _ _ a b =>
    unfold delta at *
    rw [sum_sub_distrib,sum_sub_distrib,sub_eq_zero.mp a,sub_eq_zero.mp b,sub_self]

theorem criterion :
    energy w v k (fun _ => 1) = 0 ↔ scans k w = scans k v := by
  rw [vanishes]
  simp only [one_mul]
  constructor
  · intro h
    rw [equivalence]
    intro f hf s
    have a := all_terms h (expand hf)
    rw [delta,stable_sum s,stable_sum s,sub_eq_zero] at a
    exact mul_left_cancel₀ (has_frame n).ne' a
  intro eq xs hl
  rw [delta,views_sum,views_sum,sub_eq_zero]
  exact unit_pool eq ((prod_order xs).raise hl)

assert_kernel_only criterion

end Law

end
end TetraStereo.Four
