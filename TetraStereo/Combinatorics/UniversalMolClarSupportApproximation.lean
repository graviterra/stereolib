import TetraStereo.Combinatorics.UniversalMolClarSupportRecursion

/-! # Quantitative support theorem, with a factor four per dimer

On at most 2m active sites an array with the two exact spin constraints
lies within squared distance (2/3)(4^m-1) times its forbidden mass of
a matching expansion. The bound is deliberately conservative.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
def coefficient (m : ℕ) : ℝ := (2/3) * (4^m - 1)

@[simp] theorem coefficient_zero : coefficient 0 = 0 := by simp [coefficient]
theorem coefficient_step (m : ℕ) : coefficient (m+1) = 2 + 4 * coefficient m := by
  rw [coefficient,coefficient,pow_succ]
  ring

theorem coefficient_nonneg (m : ℕ) : 0 ≤ coefficient m := by
  induction m with
  | zero => simp
  | succ m h => rw [coefficient_step];linarith

variable {V : Type*} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S : Finset V} {i a : V} {f : Spin V → ℂ} {m : ℕ}

omit [Fintype V] in
theorem delete_card (t : S.card ≤ 2*(m+1)) (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) :
    (cut S i a).card ≤ 2*m := by
  rw [cut,card_erase_of_mem (mem_erase.mpr ⟨d.symm,ha⟩),card_erase_of_mem hi]
  omega

theorem empty_approx (h : Regular ∅ f) (m : ℕ) : Approx E ∅ f (coefficient m) := by
  let x : Spin V := fun _ => false
  have e : f = f x • (fun _ : Spin V => (1:ℂ)) := by
    funext y
    simpa using h.uses y x (by simp)
  have t : f ∈ span E ∅ := e.symm ▸ Submodule.smul_mem (span E ∅) (f x)
    (Submodule.subset_span (Product.nil (E := E)))
  refine ⟨f,t,?_⟩
  simpa [mass] using mul_nonneg (coefficient_nonneg m) (loss_nonneg E ∅ f)

theorem isolated_approx (hi : i ∈ S) (u : ¬ (neighbours E S i).Nonempty) :
    Approx E S f (coefficient (m+1)) := by
  have e : loss E S f = mass f :=
    sum_congr rfl fun _ _ => mark_absent hi (fun j t => (u ⟨j,t⟩).elim) _
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [sub_zero,e,coefficient_step]
  exact le_mul_of_one_le_left (mass_nonneg _) (by linarith [coefficient_nonneg m])

theorem approximate (d : TwoDegenerate E) (h : Regular S f) (t : S.card ≤ 2*m) :
    Approx E S f (coefficient m) := by
  induction m generalizing S f with
  | zero =>
    have q : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    exact empty_approx h _
  | succ m ih =>
    by_cases n : S.Nonempty
    · obtain ⟨i,hi,le⟩ := d S n
      by_cases u : (neighbours E S i).Nonempty
      · obtain ⟨a,ha⟩ := u
        obtain ⟨ma,l⟩ := mem_neighbours.mp ha
        rw [coefficient_step]
        by_cases only : ∀ j ∈ neighbours E S i, j = a
        · have w : ({i,a} : Finset V) ⊆ S := by
            intro j mj
            simp only [mem_insert,mem_singleton] at mj
            rcases mj with rfl|rfl <;> assumption
          have v := h.sub (h.project w)
          have z : ∀ x, x i = x a → (f - project {i,a} f) x = 0 :=
            fun x k => sub_eq_zero.mpr ((uniform_two.mpr k).project f).symm
          have p := v.one hi ma l.1 z
          exact Approx.one (coefficient_nonneg _) hi ma l only h p.uses
            (split_one hi ma l.1 v.zero z) (ih p (delete_card t hi ma l.1))
        push Not at only
        obtain ⟨b,hb,ab⟩ := only
        obtain ⟨mb,r⟩ := mem_neighbours.mp hb
        have w : ({i,a,b} : Finset V) ⊆ S := by
          intro j mj
          simp only [mem_insert,mem_singleton] at mj
          rcases mj with rfl|rfl|rfl <;> assumption
        have v := h.sub (h.project w)
        have z : ∀ x, x i = x a → x i = x b → (f - project {i,a,b} f) x = 0 :=
          fun x k j => sub_eq_zero.mpr ((uniform_three.mpr ⟨k,j⟩).project f).symm
        have p := v.two hi ma mb l.1 r.1 ab.symm z
        have q := v.two hi mb ma r.1 l.1 ab (fun x k j => z x j k)
        exact Approx.two (coefficient_nonneg _) hi ma mb l r ab.symm
          (few le ha hb ab.symm) h p.uses q.uses (split_two hi ma mb l.1 r.1 ab.symm v.zero z)
          (ih p (delete_card t hi ma l.1)) (ih q (delete_card t hi mb r.1))
      exact isolated_approx hi u
    · have q := not_nonempty_iff_eq_empty.mp n
      subst S
      exact empty_approx h _

assert_kernel_only coefficient_step
assert_kernel_only approximate
end
end TetraStereo.Clar.Support
