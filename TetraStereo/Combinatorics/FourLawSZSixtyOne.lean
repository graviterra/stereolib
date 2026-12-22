import TetraStereo.Combinatorics.FourLawSZAutomatic

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)} {n : ℕ}

theorem moment_detect (hn : 0 < n) (b : Midpoint.B X n ≠ 0) :
    pairFourier X n ≠ 0 := by
  intro e
  have h := congrArg (fun z : ℂ => conj z) e
  simp only [pairFourier,map_sum,map_mul,map_intCast,map_zero,← AddChar.inv_apply_eq_conj,
    ← AddChar.neg_apply',AddChar.neg_apply,neg_neg] at h
  apply b
  rw [B_orbit,steps_sum _ (by rw [zero_pow hn.ne',zero_mul])]
  exact descend n (fun d => pairs X d.toMul.val) h

theorem opposite_detect {j : ℕ} (hj : 0 < j) (bal : n+j=p-1)
    (b : Midpoint.B X j ≠ 0) : pairFourier X n ≠ 0 := by
  intro e
  have hm (d : Steps p) : mode p n (-d) = mode p j d := by
    have one : mode p (n+j) d = 1 := by
      rw [mode_trivial,bal]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one,ZMod.pow_card_sub_one_eq_one d.toMul.ne_zero]
    rw [mode_add,AddChar.add_apply] at one
    apply mul_left_cancel₀ (clean (mode p n) d)
    rw [← (mode p n).map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,one]
  simp only [pairFourier,hm] at e
  apply b
  rw [B_orbit,steps_sum _ (by rw [zero_pow hj.ne',zero_mul])]
  exact descend j (fun d => pairs X d.toMul.val) e

namespace At61
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
abbrev Word := ZMod 61 → Bool
def sample : Word := fun i =>
  [1,2,3,11,12,13,14,15,16,18,21,25,31,33,35,36,37,39,42,44,45,47,50,51,52,55,57,59].contains i.val

theorem size : (ones sample).card = 28 := by decide +kernel

theorem residues : ∀ i : Fin 16, ¬5 ∣ i.val → Midpoint.B (ones sample) (2*i.val) ≠ 0 := by
  decide +kernel


theorem support (n : ℕ) (hn : Even n) (lo : 0 < n) (hi : n < 60) (gap : ¬10 ∣ n) :
    pairFourier (ones sample) n ≠ 0 := by
  obtain ⟨i,rfl⟩ := hn
  by_cases h : i ≤ 15
  · exact moment_detect lo (by
      rw [← two_mul]; exact residues ⟨i,by omega⟩ (by change ¬5 ∣ i;omega))
  exact opposite_detect (j := 2*(30-i)) (by omega) (by omega)
    (residues ⟨30-i,by omega⟩ (by change ¬5 ∣ 30-i;omega))

theorem recovered (w : Word) : parityCounts 6 sample = parityCounts 6 w ↔ sample ∈ views w := by
  apply automatic_six (by decide) (by rw [size];decide)
    (residues ⟨1,by decide⟩ (by decide)) (residues ⟨2,by decide⟩ (by decide))
    (support 6 (by decide) (by decide) (by decide) (by decide)) _ w
  intro n ev lo hi miss
  rw [size] at hi
  have d : 10 ∣ n := by by_contra b;exact support n ev (by omega) (by omega) b miss
  have h : n ≤ 50 := by omega
  exact ⟨support _ (ev.add (by decide)) (by omega) (by omega) (by omega),
    support _ (ev.add (by decide)) (by omega) (by omega) (by omega)⟩

assert_kernel_only moment_detect
assert_kernel_only opposite_detect
assert_kernel_only residues
assert_kernel_only recovered
#print axioms recovered
end At61
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
