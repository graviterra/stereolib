import TetraStereo.Combinatorics.FourLawPEven

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- An intersection of phase equations can be tested with a different
frequency representation for each equation. -/
theorem intersection {J : Type} (eq : Deck k x y)
    (S : J → AddChar G ℂ) (c : J → ℂ) (hl : l ≤ k)
    (powers : ∀ j m, Wave x y l (m • S j) ((c j)^m))
    (T : Finset J) (ht : l*T.card ≤ k) :
    ∃ a : G, ∀ j ∈ T, S j a = c j := by
  classical
  have pr (j : J) : Probe x y l (fun a => (hit (S j) 1 a : ℂ)) (fun a => (hit (S j) (c j) a : ℂ)) := by
    have w := powers j (Fintype.card G)
    rw [killed] at w
    have hc := w.closed eq hl
    simp only [as_sum (S j) 1 (one_pow _),as_sum (S j) _ hc,one_pow,mul_one]
    exact Probe.sum _ (powers j)
  have e := ((Probe.product T (fun j _ => pr j)).raise ht).total eq
  have h : (∑ a, ∏ j ∈ T, hit (S j) 1 a) =
      ∑ a, ∏ j ∈ T, hit (S j) (c j) a := by exact_mod_cast e
  have pos : 0 < ∑ a, ∏ j ∈ T, hit (S j) 1 a := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun a => ∏ j ∈ T, hit (S j) 1 a)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:G)))
    simp [hit]; exact pow_pos Fintype.card_pos _
  rw [h] at pos
  by_contra! bad
  refine pos.ne' (sum_eq_zero fun a _ => ?_)
  obtain ⟨j,hj,hne⟩ := bad a
  exact prod_eq_zero hj (by simp [hit,hne])


theorem one_solution (hx : Rational x) (eq : Deck 4 x y)
    (ok : ¬3 ∣ Fintype.card G) (s : AddChar G ℂ) (i : I) (h : coeff x s i ≠ 0) :
    ∃ a, s a = ratio x y s i := by
  obtain ⟨a,ha⟩ := intersection (J := Unit) (l := 3) eq (fun _ => s)
    (fun _ => ratio x y s i) (by decide) (fun _ => all_moves hx eq le_rfl ok i h)
    {()} (by simp)
  exact ⟨a,ha () (by simp)⟩

theorem doubled_pair (hx : Rational x) (eq : Deck 4 x y) (ok : ¬3 ∣ Fintype.card G)
    (s t : AddChar G ℂ) (i j : I) (hs : coeff x s i ≠ 0) (ht : coeff x t j ≠ 0) :
    ∃ a : G, s a ^ 2 = ratio x y s i ^ 2 ∧ t a ^ 2 = ratio x y t j ^ 2 := by
  let S : Bool → AddChar G ℂ := fun b => if b then s else t
  let u : Bool → I := fun b => if b then i else j
  have hn (b) : coeff x (S b) (u b) ≠ 0 := by cases b;exact ht;exact hs
  have w (b : Bool) (m : ℕ) : Wave x y 2 (m • (2 • S b)) ((ratio x y (S b) (u b) ^ 2)^m) := by
    rw [← mul_smul,mul_comm,← pow_mul]
    exact even_moves hx eq le_rfl ok _ (hn b) _
  obtain ⟨a,ha⟩ := intersection eq (fun b => 2 • S b) (fun b => ratio x y (S b) (u b) ^ 2)
    (by decide : 2 ≤ 4) w univ (by decide)
  exact ⟨a,ha true (mem_univ _),ha false (mem_univ _)⟩

theorem dependent_pair (hx : Rational x) (eq : Deck 4 x y) (ok : ¬3 ∣ Fintype.card G)
    (s t : AddChar G ℂ) (i j : I) (hs : coeff x s i ≠ 0) (ht : coeff x t j ≠ 0)
    (h : ∃ m : ℕ, m • s = t) :
    ∃ a : G, s a = ratio x y s i ∧ t a = ratio x y t j := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨a,ha⟩ := one_solution hx eq ok s i hs
  refine ⟨a,ha,?_⟩
  rw [AddChar.nsmul_apply,ha]
  exact (all_moves hx eq le_rfl ok i hs m).compare (Wave.base j ht)
    (Wave.base j (hx.neg _ _ ht)) eq le_rfl (by decide)

assert_kernel_only dependent_pair

end Spectral

end Law

end
end TetraStereo.Four
