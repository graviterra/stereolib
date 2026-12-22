import TetraStereo.Combinatorics.FourLawRUCancelFull
import TetraStereo.Combinatorics.FourLawSZCounts
import TetraStereo.Combinatorics.FourLawSZShiftVander

/-! Six-site tests on a centered translate of the reference minority color. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Midpoint Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

def Solves (X : Finset (ZMod p)) :=
  ∀ Y, SixCounts X Y → PairCounts X Y → Centered X Y → X = Y ∨ X = Midpoint.refl Y

theorem use_shift (hp : Odd p) (tie : Tie6 v w)
    (shift : ∃ d, profile w = fun u => profile v (d+u))
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    (test : ∀ a : ZMod p, (∑ b ∈ move (ones v) a, b) = 0 → Solves (move (ones v) a)) :
    v ∈ views w := by
  obtain ⟨d,hd⟩ := shift
  let u := step 0 (-d).toMul w
  have hu : u ∈ views w := has_view.mpr ⟨0,(-d).toMul,.inl rfl⟩
  have eq : profile u = profile v := by
    funext t j
    have e : profile u t j = profile w (t + -d) j :=
      congrArg Complex.ofReal (shifted (t.toMul,false,[0,j]) w 0 (-d).toMul false)
    simp only [e,hd,show d+(t + -d) = t by abel]
  have mass : wt u = wt v := (wt_step w 0 (-d).toMul).trans tie.same.symm
  have sz := mass
  rw [wt_card,wt_card,Nat.cast_inj] at sz
  obtain ⟨x,hx,wx,px,cx,a,xa⟩ := center_word v pos (by omega)
  obtain ⟨y,hy,wy,py,cy,_⟩ := center_word u (by omega) (by omega)
  have same := wx.trans (wy.trans mass).symm
  have pair := pair_counts same (px.trans (py.trans eq).symm)
  have obs : scans 6 x = scans 6 y := (view_eq hx _).trans (tie.eq.trans
    ((view_eq hu _).symm.trans (view_eq hy _).symm))
  have counts := six_counts ⟨same,no_tie hp _,obs⟩
  rw [wt_card,wt_card,Nat.cast_inj] at wx same
  have sol : Solves (ones x) := by
    rw [xa] at cx ⊢
    exact test a cx
  have result : x ∈ views y := by
    rcases sol _ counts pair ⟨MirrorBits.nonzero_two hp,same,by omega,by omega,cx,cy⟩ with h|h
    · apply moved 0 1
      simpa using h
    apply moved 0 (-1)
    simpa [Midpoint.refl] using h
  exact cap p _ _ ((view_eq hx _).symm.trans
    ((view_eq result _).trans ((view_eq hy _).trans (view_eq hu _))))


def PairTest (x : ZMod p → Bool) : Prop :=
  (Odd ((p-1)/2) ∧ ((∃ q a : ℕ, q.Prime ∧ (p-1)/2 = q^a) ∨
             (∃ q l : ℕ, q.Prime ∧ l.Prime ∧ (p-1)/2 = q*l))) ∨
    (∃ g s, Binary.Generated g ∧ Binary.WideSupport (profile x) g s)

theorem six_test (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    (test : ∀ a : ZMod p, (∑ b ∈ move (ones v) a, b) = 0 → Solves (move (ones v) a))
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  have finish {y} (t : Tie6 v y) : v ∈ views y := by
    refine use_shift hp t ?_ pos bound test
    rcases pr with ⟨ho,shape⟩|⟨g,s,hg,hs⟩
    · exact Completion.shaped_align hp ho shape t
    exact Binary.wide_align hg (Binary.profile_rat v) (Binary.profile_rat y)
      (Binary.profile_deck t) hs
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h _⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact finish ⟨e,no_tie hp _,eq⟩
  have f := finish (y := flip w) ⟨e,no_tie hp _,eq.trans (view_eq (complement w) 6).symm⟩
  exact cap p _ _ ((view_eq f _).trans (view_eq (complement w) _))

variable {R : Type*} [CommRing R] [IsDomain R] {X : Finset (ZMod p)}

omit [IsDomain R] in
theorem move_active (ρ : R →+* ZMod p) (a : ZMod p) {n : ℕ} (h : Active X ρ n) :
    Active (move X a) ρ n := by
  obtain ⟨w,v,v₁,v₂,v₃,v₄,v₅⟩ := h
  refine ⟨w,v,v₁,v₂,v₃,v₄,?_⟩
  have inj : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  simpa only [detector,move,sum_image inj.injOn,add_sub_add_right_eq_sub] using v₅

theorem neighbor_six (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    (ρ : R →+* ZMod p) (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (six : Active (ones v) ρ 6)
    (cover : ∀ n, Even n → 8 ≤ n → n ≤ 2*(ones v).card → ¬Active (ones v) ρ n →
      Active (ones v) ρ (n+2) ∧ Active (ones v) ρ (n+4)) (w : ZMod p → Bool) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply six_test hp pr pos bound _ w
  intro a _ Y ct pc ce
  refine by_neighbors ρ ct pc ce (by rwa [move_B]) (by rwa [move_B]) (move_active ρ a six) ?_
  intro n en lo hi gap
  rw [move_size] at hi
  exact (cover n en lo hi (mt (move_active ρ a) gap)).imp (move_active ρ a) (move_active ρ a)

theorem anchor_six (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p) (ρ : R →+* ZMod p)
    (test : ∀ a : ZMod p, let X := move (ones v) a
             (∑ b ∈ X, b) = 0 → ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card →
              ¬Active X ρ n → Closure X (Active X ρ) (n-2)) (w : ZMod p → Bool) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply six_test hp pr pos bound _ w
  intro a ca Y ct pc ce
  exact by_anchors ρ ct pc ce (test a ca)

assert_kernel_only use_shift
assert_kernel_only six_test
assert_kernel_only neighbor_six
assert_kernel_only anchor_six
#print axioms neighbor_six
#print axioms anchor_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
