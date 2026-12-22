import TetraStereo.Combinatorics.FourLawSZRegister
import TetraStereo.Combinatorics.FourLawSZReduce
import TetraStereo.Combinatorics.FourLawSZMarks

/-! Universal twelve-site reconstruction from the parity law. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Midpoint Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

theorem detected {i : ℕ} (pos : 0 < i) (h : H (ones v) i ≠ 0) :
    Live v (mode p (i+1)) := by
  by_contra bad
  have hz : ∀ j, coeff (light 3 v) (mode p (i+1)) j = 0 :=
    fun j => not_ne_iff.mp (fun n => bad ⟨j,n⟩)
  apply h
  rw [H_orbit _ i pos]
  refine sum_eq_zero fun j _ => ?_
  exact mul_eq_zero_of_right _ (descend (i+1) (fun d => marks (ones v) d.toMul.val j)
    (marks_zero _ hz j))

theorem compared (hp : Odd p) (mat : Matches v w) : TripleTest (ones v) (ones w) := by
  intro i j ei ej pi' pj' _ _ hi hj
  have pi : 0 < i := by omega
  have pj : 0 < j := by omega
  have oi : Odd (i+1) := by obtain ⟨k,hk⟩ := ei;exact ⟨k,by omega⟩
  have oj : Odd (j+1) := by obtain ⟨k,hk⟩ := ej;exact ⟨k,by omega⟩
  have he := mat (mode p (i+1)) (mode p (j+1)) (mode_odd hp oi) (mode_odd hp oj)
    (hi.imp (detected pi) (detected pi)) (hj.imp (detected pj) (detected pj))
  rw [← mode_add,show i+1+(j+1) = i+j+2 by omega] at he
  rw [J_orbit _ _ (by omega),J_orbit _ _ (by omega)]
  refine sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  exact descend_eq (i+j+2) (fun d => marks (ones v) d.toMul.val l)
    (fun d => marks (ones w) d.toMul.val l) (marks_eq _ he l)


theorem moved (a : ZMod p) (d : (ZMod p)ˣ)
    (e : ones v = (ones w).image (fun b => a + b*d.val)) : v ∈ views w := by
  have hw : w ∈ views v := by
    refine has_view.mpr ⟨a,d,.inl ?_⟩
    funext b
    have f : (a+b*d.val) ∈ ones v ↔ b ∈ ones w := by
      rw [e,mem_image]
      refine ⟨?_,fun h => ⟨b,h,rfl⟩⟩
      rintro ⟨c,hc,eq⟩
      have hcb : c = b := mul_right_cancel₀ d.ne_zero (add_left_cancel eq)
      rwa [← hcb]
    simp only [ones,mem_filter,mem_univ,true_and] at f
    exact Bool.eq_iff_iff.mpr f.symm
  exact cap p _ _ (view_eq hw _).symm

theorem resolves_small (hp : Odd p) (same : wt v = wt w) (eq : scans 12 v = scans 12 w)
    (bound : 2*(ones v).card < p) : v ∈ views w := by
  by_cases small : (ones v).card ≤ 12
  · exact (minority (by decide) (by decide) (.inl small)).mp
      ((one_arity (by decide) (by decide)).mpr eq)
  rcases register hp same eq with h|⟨z,hz,sz,pr,ma⟩
  · exact h
  have zw := sz.trans same
  have Bsame := B_of_pairs (pairs_eq pr zw)
  rw [wt_card,wt_card,Nat.cast_inj] at sz zw
  have m : z ∈ views w := by
    rcases by_triples_uncentered (MirrorBits.nonzero_two hp) zw (by omega) (by omega)
      Bsame (compared hp ma) with ⟨a,ha⟩|⟨a,ha⟩
    · apply moved a 1
      simpa only [Units.val_one,mul_one,add_comm a] using ha
    apply moved a (-1)
    simpa only [Units.val_neg,Units.val_one,mul_neg,mul_one,sub_eq_add_neg] using ha
  exact cap p _ _ ((view_eq hz _).symm.trans (view_eq m _))

theorem complement (x : ZMod p → Bool) : flip x ∈ views x := by
  apply has_view.mpr
  refine ⟨0,1,Or.inr ?_⟩
  funext i;simp [flip,step]

theorem resolves (hp : Odd p) (same : wt v = wt w) (eq : scans 12 v = scans 12 w) :
    v ∈ views w := by
  by_cases h : 2*(ones v).card < p
  · exact resolves_small hp same eq h
  have size := wt_flip v
  rw [wt_card,wt_card] at size
  have a : (ones (flip v)).card + (ones v).card = p := by exact_mod_cast (eq_sub_iff_add_eq.mp size)
  have small : 2*(ones (flip v)).card < p := by obtain ⟨n,hn⟩ := hp; omega
  have e := resolves_small hp (v := flip v) (w := flip w) (by rw [wt_flip,wt_flip,same])
    ((view_eq (complement v) _).trans (eq.trans (view_eq (complement w) _).symm)) small
  exact cap p _ _ ((view_eq (complement v) _).symm.trans
    ((view_eq e _).trans (view_eq (complement w) _)))


theorem twelve (p : ℕ) [Fact p.Prime] : orderAt p ≤ 12 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|h
  · exact cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  have hp := Nat.odd_iff.mpr h
  apply cutoff.mpr
  intro x y eq
  rcases wt_layer (project_scans (by decide : 2 ≤ 12) eq.symm) with e|e
  · exact resolves hp e eq
  have m := resolves hp e (eq.trans (view_eq (complement y) 12).symm)
  exact cap p _ _ ((view_eq m _).trans (view_eq (complement y) _))

theorem parity_twelve (p : ℕ) [Fact p.Prime] (x y : ZMod p → Bool) :
    parityCounts 12 x = parityCounts 12 y ↔ x ∈ views y :=
  (exact_parity (by decide : Even 12) (by decide)).mp (twelve p) x y

theorem interval (p : ℕ) [Fact p.Prime] (h : 5 ∣ p-1) :
    6 ≤ orderAt p ∧ orderAt p ≤ 12 :=
  ⟨Anchor.Resolve.Seven.Decagon.six_needed h,twelve p⟩

assert_kernel_only detected
assert_kernel_only compared
assert_kernel_only twelve
assert_kernel_only parity_twelve
assert_kernel_only interval
#print axioms twelve
#print axioms parity_twelve
#print axioms interval
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
