import TetraStereo.Combinatorics.FourLawSZTwelve
import TetraStereo.Combinatorics.FourLawSZAnchors
import TetraStereo.Combinatorics.FourLawSZShiftFinal

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Midpoint Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

theorem six_counts (tie : Tie6 v w) : SixCounts (ones v) (ones w) := by
  intro Q good
  let W (z : Midpoint.Six (ZMod p)) := if Q z then (1:ZMod p) else 0
  have inv (a : ZMod p) (u : (ZMod p)ˣ) (z) : W (Completion.move a u z) = W z := by
    change W (act a u.val z) = _
    unfold W
    simp only [good a _ u.ne_zero z]

  have e : Completion.lifted W v = Completion.lifted W w := by
    have h := Spacing.oriented (by decide : Even 6) tie.same tie.ub tie.eq (Completion.lifted_order W)
    apply Nat.cast_injective (R := ℝ)
    apply h
    intro a u v
    apply congrArg (Nat.cast (R := ℝ))
    apply Finset.sum_equiv (Completion.move a u)
    · intro z
      simp [Completion.tuples,Completion.move,ones,step,gridPerm]
    exact fun z _ => congrArg ZMod.val (inv a u z).symm
  simpa [Completion.lifted,W,Midpoint.tuples,Completion.tuples,apply_ite ZMod.val,
    ← Finset.sum_filter] using e

theorem pair_card (X : Finset (ZMod p)) (d : ZMod p) :
    (((X ×ˢ X).filter (fun z => z.1-z.2=d)).card : ℤ) = pairs X d := by
  let F := univ.filter (fun b : ZMod p => b ∈ X ∧ b+d ∈ X)
  have h : ((X ×ˢ X).filter (fun z => z.1-z.2=d)).card = F.card := by
    apply card_bij (fun z _ => z.2)
    · rintro ⟨a,b⟩ hz
      simp only [mem_filter,mem_product] at hz
      have e : b+d = a := by rw [← hz.2];abel
      simp [F,hz.1.2,e,hz.1.1]
    · rintro ⟨a,b⟩ ha ⟨c,e⟩ hc rfl'
      simp only [mem_filter,mem_product] at ha hc
      change b = e at rfl'
      subst e
      have hac : a = c := by linear_combination ha.2 - hc.2
      rw [hac]
    · intro b hb
      simp only [F,mem_filter,mem_univ,true_and] at hb
      exact ⟨(b+d,b),by simp [hb.1,hb.2],rfl⟩
  rw [h,show (F.card : ℤ) = ∑ _x ∈ F, (1:ℤ) by simp,pairs]; unfold F; rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases a : b ∈ X <;> by_cases h : b+d ∈ X <;> simp [tick,a,h]

theorem pair_counts (hs : wt v = wt w) (h : profile v = profile w) :
    PairCounts (ones v) (ones w) := by
  intro d
  apply Nat.cast_injective (R := ℤ)
  rw [pair_card,pair_card,pairs_eq h hs]


theorem center_word (x : ZMod p → Bool) (pos : 0 < (ones x).card) (lt : (ones x).card < p) :
    ∃ z, z ∈ views x ∧ wt z = wt x ∧ profile z = profile x ∧
      (∑ b ∈ ones z, b) = 0 ∧ ∃ a, ones z = move (ones x) a := by
  obtain ⟨a,ha⟩ := move_center lt pos
  let z := step (-a) 1 x
  have e : ones z = move (ones x) a := by
    ext b
    simp only [z,step,ones,mem_filter,mem_univ,true_and,move,mem_image,mul_one]
    constructor
    · exact fun h => ⟨-a+b,h,by abel⟩
    rintro ⟨c,hc,rfl⟩
    rwa [show -a+(c+a) = c by abel]
  refine ⟨z,has_view.mpr ⟨-a,1,.inl rfl⟩,wt_step x (-a) 1,?_,by rw [e,ha],a,e⟩
  funext d j
  have s := shifted (d.toMul,false,[0,j]) x (-a) 1 false
  simp only [mul_one] at s
  exact congrArg Complex.ofReal s

assert_kernel_only six_counts
assert_kernel_only pair_counts
assert_kernel_only center_word
#print axioms six_counts
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
