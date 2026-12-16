import TetraStereo.Combinatorics.FourLawPToggle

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

theorem powered_hit (eq : Deck k x y) (hl : l ≤ k) (s : AddChar G ℂ) (c : ℂ)
    (pw : ∀ m : ℕ, Wave x y l (m • s) (c^m)) :
    Probe x y l (fun a => (hit s 1 a : ℂ)) (fun a => (hit s c a : ℂ)) := by
  have w := pw (Fintype.card G)
  rw [killed] at w
  have hc := w.closed eq hl
  simp only [as_sum s 1 (one_pow _),as_sum s _ hc,one_pow,mul_one]
  exact Probe.sum _ pw

/-- A three-slot and a two-slot test recover the first phase exactly
and the second up to sign. Only the latter needs a toggle. -/
theorem unequal_pair (hx : Rational x) (eq : Deck 5 x y) (ok : ¬3 ∣ Fintype.card G)
    (s t : AddChar G ℂ) (i j : I) (hs : coeff x s i ≠ 0) (ht : coeff x t j ≠ 0)
    (toggle : ∃ w, s w = 1 ∧ t w = -1) :
    ∃ a : G, s a = ratio x y s i ∧ t a = ratio x y t j := by
  have one := powered_hit eq (by decide : 3 ≤ 5) s _ (all_moves hx eq (by decide) ok i hs)
  have two := powered_hit eq (by decide : 2 ≤ 5) (2 • t) (ratio x y t j ^ 2) (by
    intro m
    rw [← mul_smul,mul_comm,← pow_mul]
    exact even_moves hx eq (by decide) ok j ht m)
  have e := (one.mul two).total eq
  have h : (∑ a, hit s 1 a * hit (2 • t) 1 a) =
      ∑ a, hit s (ratio x y s i) a * hit (2 • t) (ratio x y t j ^ 2) a := by
    exact_mod_cast e
  have pos : 0 < ∑ a, hit s 1 a * hit (2 • t) 1 a := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun a => hit s 1 a * hit (2 • t) 1 a)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:G)))
    simp [hit,Fintype.card_pos]
  rw [h] at pos
  obtain ⟨a,ha,ha'⟩ : ∃ a, s a = ratio x y s i ∧ t a ^ 2 = ratio x y t j ^ 2 := by
    by_contra! bad
    refine pos.ne' (sum_eq_zero fun a _ => ?_)
    by_cases g : s a = ratio x y s i
    · simp [hit,AddChar.nsmul_apply,bad a g]
    simp [hit,g]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha' with g|g
  · exact ⟨a,ha,g⟩
  obtain ⟨w,hw,hw'⟩ := toggle
  exact ⟨a+w,by rw [s.map_add_eq_mul,hw,mul_one,ha],by rw [t.map_add_eq_mul,hw',g];ring⟩

theorem five_pair [IsAddCyclic G] {a b : ℕ} (card : Fintype.card G = 2^a*q^b)
    (hq : q.Prime) (h2 : 2 < q) (hx : Rational x) (eq : Deck 5 x y)
    (ok : ¬3 ∣ Fintype.card G) (s t : AddChar G ℂ) (i j : I) (hs : coeff x s i ≠ 0)
    (ht : coeff x t j ≠ 0) : ∃ a : G, s a = ratio x y s i ∧ t a = ratio x y t j := by
  have eq' : Deck 4 x y := fun L h => eq L (by omega)
  rcases toggle card hq h2 s t with d|d|d|d
  · exact dependent_pair hx eq' ok s t i j hs ht d
  · obtain ⟨z,u,v⟩ := dependent_pair hx eq' ok t s j i ht hs d
    exact ⟨z,v,u⟩
  · exact unequal_pair hx eq ok s t i j hs ht d
  obtain ⟨z,u,v⟩ := unequal_pair hx eq ok t s j i ht hs d
  exact ⟨z,v,u⟩

assert_kernel_only five_pair

end Spectral

end Law

end
end TetraStereo.Four
