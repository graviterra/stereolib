import TetraStereo.Combinatorics.UniversalRingNetworkSensorJoint

/-!
# Relative permutations between failures

A failed test in one experiment and a failed test in another can be
recorded using their relative permutation alone. With one entry per
ordered pair of failures, its peaks recover the ordered product of the
success subgroups. If the histogram is nonconstant, its level gap also
gives their intersection order. Taking the same experiment twice recovers
the entire success subgroup.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Failure
open scoped Classical
noncomputable section
variable {M : Type} [Group M]

def product (H K : Subgroup M) (x : M) := ∃ a ∈ H, ∃ b ∈ K, a * b = x

theorem translate (H K : Subgroup M) (x : M) :
    product H K x ↔ ∃ g ∈ H, g * x ∈ K := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a⁻¹,H.inv_mem ha,by simpa using hb⟩
  rintro ⟨g,h,k⟩
  exact ⟨g⁻¹,H.inv_mem h,g*x,k,inv_mul_cancel_left g x⟩

theorem same (H : Subgroup M) (x : M) : product H H x ↔ x ∈ H := by
  exact ⟨by rintro ⟨a,ha,b,hb,rfl⟩; exact H.mul_mem ha hb,
    fun h => ⟨1,H.one_mem,x,h,one_mul x⟩⟩

variable [Fintype M]

/-- The failed pair is (g,g*x), so its relative element is g⁻¹*(g*x) = x. -/
def histogram (H K : Subgroup M) (x : M) : ℕ :=
  ∑ g : M, if g ∉ H ∧ g * x ∉ K then 1 else 0

private def joint (H K : Subgroup M) (x : M) : ℕ :=
  ∑ g : M, if g ∈ H ∧ g * x ∈ K then 1 else 0

private theorem mass (H : Subgroup M) :
    (∑ g : M, if g ∈ H then 1 else 0 : ℕ) = Nat.card H := by
  rw [Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_id]

private theorem complement (H K : Subgroup M) (x : M) :
    histogram H K x + Nat.card H + Nat.card K = Fintype.card M + joint H K x := by
  have shift : (∑ g : M, if g * x ∈ K then 1 else 0 : ℕ) = Nat.card K := by
    exact (Equiv.sum_comp (Equiv.mulRight x) (fun g => if g ∈ K then 1 else 0)).trans (mass K)
  have full : (∑ _g : M, 1 : ℕ) = Fintype.card M := by simp
  rw [← mass H,← shift,← full,histogram,joint,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro g _
  by_cases h : g ∈ H <;> by_cases k : g*x ∈ K <;> simp [h,k]

private theorem joint_eq (H K : Subgroup M) (x : M) :
    joint H K x = if product H K x then Nat.card (H ⊓ K : Subgroup M) else 0 := by
  split
  · rename_i h
    obtain ⟨g,a,b⟩ := (translate H K x).mp h
    rw [joint,← Equiv.sum_comp (Equiv.mulRight g),← mass (H ⊓ K)]
    refine Finset.sum_congr rfl ?_
    intro y _
    have mem : y ∈ (H ⊓ K : Subgroup M) ↔ y ∈ H ∧ y ∈ K := Iff.rfl
    change (if y*g ∈ H ∧ y*g*x ∈ K then 1 else 0 : ℕ) = _
    simp only [mul_assoc,H.mul_mem_cancel_right a,K.mul_mem_cancel_right b,mem]
  rename_i n
  exact Finset.sum_eq_zero fun g _ => if_neg fun e =>
    n ((translate H K x).mpr ⟨g,e.1,e.2⟩)

/-- The histogram has two possible levels, separated by the common
subgroup size. Their locations recover the ordered product. -/
theorem levels (H K : Subgroup M) (x : M) :
    histogram H K x + Nat.card H + Nat.card K = Fintype.card M +
      if product H K x then Nat.card (H ⊓ K : Subgroup M) else 0 := by
  rw [complement,joint_eq]

theorem identity (H K : Subgroup M) :
    histogram H K 1 + Nat.card H + Nat.card K =
      Fintype.card M + Nat.card (H ⊓ K : Subgroup M) := by
  rw [levels,if_pos (show product H K 1 from ⟨1,H.one_mem,1,K.one_mem,one_mul 1⟩)]

theorem gap (H K : Subgroup M) (x : M) :
    histogram H K 1 = histogram H K x +
      if product H K x then 0 else Nat.card (H ⊓ K : Subgroup M) := by
  have a := identity H K
  have b := levels H K x
  split <;> split at b <;> first | contradiction | omega

theorem peak (H K : Subgroup M) (x : M) :
    histogram H K x = histogram H K 1 ↔ product H K x := by
  have pos : 0 < Nat.card (H ⊓ K : Subgroup M) := Nat.card_pos
  have a := gap H K x
  by_cases h : product H K x
  · rw [if_pos h,add_zero] at a
    exact iff_of_true a.symm h
  rw [if_neg h] at a
  exact iff_of_false (by omega) h

theorem flat (H K : Subgroup M) :
    (∀ x y, histogram H K x = histogram H K y) ↔ ∀ x, product H K x := by
  exact ⟨fun h x => (peak H K x).mp (h x 1),
    fun h x y => ((peak H K x).mpr (h x)).trans ((peak H K y).mpr (h y)).symm⟩

theorem reversal (H K : Subgroup M) :
    (∀ x, histogram H K x = histogram K H x) ↔
      ∀ x, product H K x ↔ product K H x := by
  constructor
  · intro h x
    rw [← peak,← peak,h x,h 1]
  intro h x
  have a := levels H K x
  have b := levels K H x
  rw [inf_comm K H] at b
  simp only [h x] at a
  omega

/-- Failure multiplicities alone recover an arbitrary subgroup. -/
theorem recover (H : Subgroup M) (x : M) :
    histogram H H x = histogram H H 1 ↔ x ∈ H :=
  (peak H H x).trans (same H x)

/-- At index greater than two every relative permutation occurs,
so its presence or absence alone provides no discrimination. -/
theorem full_support (H : Subgroup M) (x : M)
    (h : 2 * Nat.card H < Fintype.card M) :
    0 < histogram H H x := by
  have a := levels H H x
  omega

/-- At index two the support itself recovers the subgroup. -/
theorem index_two (H : Subgroup M) (x : M)
    (h : 2 * Nat.card H = Fintype.card M) :
    0 < histogram H H x ↔ x ∈ H := by
  have a := levels H H x
  have pos : 0 < Nat.card H := Nat.card_pos
  simp only [same,inf_idem] at a
  by_cases b : x ∈ H
  · rw [if_pos b] at a
    exact iff_of_true (by omega) b
  rw [if_neg b] at a
  exact iff_of_false (by omega) b

assert_kernel_only translate
assert_kernel_only same
assert_kernel_only levels
assert_kernel_only identity
assert_kernel_only gap
assert_kernel_only peak
assert_kernel_only flat
assert_kernel_only reversal
assert_kernel_only recover
assert_kernel_only full_support
assert_kernel_only index_two
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Failure
