import TetraStereo.Combinatorics.ContactDense

/-! # From local propagation to additive labels on populated cells

Cells of size at most five averaging more than 9/2 have a strict
majority of full cells. Four simultaneous translates can always be
chosen with total deficit at most one. This transfers every pair-sum
relation among full cells to the labels. The dense extension theorem
then determines the label at every populated cell.
-/

namespace TetraStereo.Combinatorics.ContactCells

open Finset ContactDense

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
  {w : G → ℕ} {g : G → H}

def full (w : G → ℕ) := univ.filter (fun x => w x = 5)

def Propagates (w : G → ℕ) (g : G → H) : Prop :=
  ∀ x y, w x = 5 → 4 ≤ w y → 0 < w (x + y) → g (x + y) = g x + g y

omit [AddCommGroup G] in
theorem majority (cap : ∀ x, w x ≤ 5) (large : 9 * Fintype.card G < 2 * ∑ x, w x) :
    Fintype.card G < 2 * (full w).card := by
  have bound (x : G) (_ : x ∈ univ) : w x ≤ 4 + if w x = 5 then 1 else 0 := by
    have := cap x
    split <;> omega
  have b := sum_le_sum bound
  rw [sum_add_distrib, sum_const, card_univ, ← card_filter] at b
  change (∑ x, w x) ≤ Fintype.card G * 4 + (full w).card at b
  omega

/-- The four weights can simultaneously sum to at least 19. Repeated
offsets are included and counted with their multiplicities. -/
theorem four_shifts (large : 9 * Fintype.card G < 2 * ∑ x, w x) (p a c : G) :
    ∃ t, 19 ≤ w t + w (t + p) + w (t + a) + w (t + c) := by
  have shift (x : G) : (∑ t, w (t + x)) = ∑ t, w t :=
    Fintype.sum_equiv (Equiv.addRight x) _ w fun _ => rfl
  by_contra h
  have low (t : G) (_ : t ∈ univ) :
      w t + w (t + p) + w (t + a) + w (t + c) ≤ 18 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun bad => h ⟨t,bad⟩)
  have le := sum_le_sum low
  simp only [sum_add_distrib, shift, sum_const, card_univ] at le
  change (∑ t, w t) + (∑ t, w t) + (∑ t, w t) + (∑ t, w t) ≤ Fintype.card G * 18 at le
  omega

omit [Fintype G] in
private theorem diagonal (prop : Propagates w g)
    {a b t : G} (ha : w a = 5) (hb : w b = 5)
    (ht : 4 ≤ w t) (htt : 0 < w (t + (a + b))) (hat : 4 ≤ w (t + a)) :
    g (t + (a + b)) = (g a + g b) + g t := by
  have left := prop a t ha ht (by rw [add_comm]; omega)
  have eq : b + (t + a) = t + (a + b) := by rw [add_comm b, add_assoc]
  have right := prop b (t + a) hb hat (by rw [eq]; exact htt)
  rw [eq] at right
  rw [add_comm a t] at left
  rw [right, left, ← add_assoc, add_comm (g b)]

/-- Propagation forces preservation of all equal pair sums on the full
cells. Both paths from t use only cells of weight at least four. -/
theorem full_relations (cap : ∀ x, w x ≤ 5)
    (large : 9 * Fintype.card G < 2 * ∑ x, w x) (prop : Propagates w g) :
    Respects (full w) g := by
  intro a ha b hb c hc d hd eq
  obtain ⟨t,h⟩ := four_shifts large (a + b) a c
  have h0 := cap t
  have h1 := cap (t + (a + b))
  have h2 := cap (t + a)
  have h3 := cap (t + c)
  have left := diagonal prop (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (t := t) (by omega) (by omega) (by omega)
  have right := diagonal prop (mem_filter.mp hc).2 (mem_filter.mp hd).2
    (t := t) (by omega) (by rw [← eq]; omega) (by omega)
  rw [eq] at left
  exact add_right_cancel (left.symm.trans right)

/-- Local propagation is equivalent to a unique additive extension on
the populated cells. Propagation already forces the zero label at zero. -/
theorem extension_iff (binary : ∀ x : G, x + x = 0)
    (cap : ∀ x, w x ≤ 5) (large : 9 * Fintype.card G < 2 * ∑ x, w x) (zero : w 0 = 5) :
    Propagates w g ↔ ∃! F : G →+ H, ∀ x, 0 < w x → F x = g x := by
  constructor
  · intro prop
    have dense := majority cap large
    have z : (0 : G) ∈ full w := mem_filter.mpr ⟨mem_univ _,zero⟩
    have g0 : g 0 = 0 := by
      have h := prop 0 0 zero (by omega) (by rw [zero_add]; omega)
      rw [zero_add] at h
      exact add_left_cancel ((add_zero (g 0)).trans h).symm
    obtain ⟨F,hF,unique⟩ := (ContactDense.extension_iff binary dense z).mp
      ⟨g0, full_relations cap large prop⟩
    refine ⟨F, ?_, fun L hL => unique L fun x hx => hL x (by rw [(mem_filter.mp hx).2]; decide)⟩
    intro x hx
    obtain ⟨a,ha,hax,_⟩ := translated_triple binary dense x x
    have eq : a + (a + x) = x := by rw [← add_assoc, binary, zero_add]
    have h := prop a (a + x) (mem_filter.mp ha).2
      (by rw [(mem_filter.mp hax).2]; decide) (by rw [eq]; exact hx)
    have p := F.map_add a (a + x)
    rw [eq, hF _ ha, hF _ hax] at p
    rw [eq] at h
    exact p.trans h.symm
  · rintro ⟨F,h,_⟩ x y hx hy hxy
    rw [← h _ hxy, ← h x (by omega), ← h y (by omega), map_add]

assert_kernel_only TetraStereo.Combinatorics.ContactCells.majority
assert_kernel_only TetraStereo.Combinatorics.ContactCells.four_shifts
assert_kernel_only TetraStereo.Combinatorics.ContactCells.full_relations
assert_kernel_only TetraStereo.Combinatorics.ContactCells.extension_iff

end TetraStereo.Combinatorics.ContactCells
