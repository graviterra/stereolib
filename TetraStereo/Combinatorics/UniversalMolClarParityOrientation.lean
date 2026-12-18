import TetraStereo.Combinatorics.UniversalMolClarParityGauge

/-! # Selecting a phase and a conjugation representative -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D : Type*} {r : D} {s : Drop r} {z y : Space (Axes r)}

theorem phase_one {u : ℂ} (p : 0 < y (root r)) (q : 0 ≤ z (root r))
    (n : Complex.normSq u = 1)
    (e : (z (root r) : ℂ) = u * (y (root r) : ℂ)) : u = 1 := by
  have w := congrArg Complex.normSq e
  rw [map_mul,n,one_mul,Complex.normSq_ofReal,Complex.normSq_ofReal] at w
  have f : z (root r) = y (root r) := by nlinarith
  have j : (y (root r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  rw [f] at e
  exact mul_right_cancel₀ j (e.symm.trans (one_mul _).symm)

theorem oriented (p : y ∈ positive (Axes r)) (q : chamber (root r) (mark s) z)
    (e : Aligned (emit r y) (emit r z)) : z = y := by
  obtain ⟨u,n,m|m⟩ := e
  · have b := congrFun m r
    rw [emit_root,Pi.smul_apply,emit_root,smul_eq_mul] at b
    rw [phase_one (p _) q.1 n b,one_smul] at m
    exact emit_inj r m
  have b := congrFun m r
  simp only [Pi.smul_apply,smul_eq_mul,emit_root,Complex.conj_ofReal] at b
  rw [phase_one (p _) q.1 n b,one_smul] at m
  have t := congrArg Complex.im (congrFun m s.val)
  simp only [emit_mark,Complex.conj_im] at t
  linarith [p (mark s),q.2]

variable [Fintype D]

def mirrors (s : Drop r) : Finset (Axes r) :=
  (univ.erase s).image mark

theorem root_clear (s : Drop r) : root r ∉ mirrors s := by
  simp [root,mirrors,mark]

theorem mark_clear (s : Drop r) : mark s ∉ mirrors s := by
  simp [mirrors,mark]

theorem many_mirrors (s : Drop r) (a : 3 ≤ Fintype.card D) : (mirrors s).Nonempty := by
  have p : 0 < (univ.erase s).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,drop_card]
    omega
  exact (card_pos.mp p).image _

theorem twist_conj (e : z (mark s) = 0) :
    emit r (twist (mirrors s) z) = fun i => conj (emit r z i) := by
  funext i
  apply Complex.ext
  · simp [emit_re,twist,mirrors,mark]
  by_cases t : i = r
  · subst i
    simp [emit_root]
  let j : Drop r := ⟨i,t⟩
  change (emit r _ j.val).im = (conj (emit r z j.val)).im
  rw [emit_mark,Complex.conj_im,emit_mark]
  by_cases v : j = s
  · rw [v]
    simp [twist,mark_clear,e]
  simp [twist,mirrors,mark,v]

assert_kernel_only oriented
assert_kernel_only twist_conj
end
end TetraStereo.Clar.Parity
