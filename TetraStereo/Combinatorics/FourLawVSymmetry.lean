import TetraStereo.Combinatorics.FourLawVOrigin

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

def Around (x : ZMod p → Bool) (u : (ZMod p)ˣ) := ∃ c, Fixed (step c 1 x) u

theorem inherited (t : Tie6 x y) (hx : Fixed x u) : Around y u := by
  by_cases one : u.val = 1
  · exact ⟨0,fun i => by rw [one,mul_one]⟩
  have g : ∃ a, step 0 u y = step a 1 y := by
    apply prime_inner p
    intro L h
    have e := congrFun (congrFun (transfer t hx) 0) (⟨L,h⟩ : Channel p 3)
    rw [add_zero] at e
    change (trans L (step 0 u y) : ℂ) = trans L (step 0 1 y) at e
    rw [show step 0 1 y = y by funext i;simp [step]] at e
    exact Complex.ofReal_injective e
  obtain ⟨a,ha⟩ := g
  let c := a*u.val/(u.val-1)
  have ne := sub_ne_zero.mpr one
  refine ⟨c,fun i => ?_⟩
  have e := congrFun ha (c+i-a)
  change y (0+(c+i-a)*u.val) = y (a+(c+i-a)*1) at e
  have left : (c+i-a)*u.val = c+i*u.val := by
    unfold c
    field_simp
    ring
  rw [left,zero_add,mul_one,show a+(c+i-a)=c+i by ring] at e
  simpa only [step,mul_one] using e

theorem shift (x : ZMod p → Bool) (c : ZMod p) (k : ℕ) :
    scans k (step c 1 x) = scans k x := view_eq (has_view.mpr ⟨c,1,Or.inl rfl⟩) k

theorem fixed_six (t : Tie6 x y) (hx : Fixed x u) (cl : Closes u) :
    x ∈ views y := by
  obtain ⟨c,hy⟩ := inherited t hx
  have e := identify (y := step c 1 y)
    ⟨t.same.trans (wt_step y c 1).symm,t.ub,t.eq.trans (shift y c 6).symm⟩ hx hy cl
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl x y
    ((view_eq e _).trans (shift y c _))

/-- Symmetry at an arbitrary, unobserved center of just the reference
word suffices. No distinguished site or registered color is required. -/
theorem symmetry_six (hp : Odd p) (hx : Around x u) (cl : Closes u) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h 6⟩
  obtain ⟨c,hc⟩ := hx
  have pick (v : ZMod p → Bool) (h : wt x = wt v) (e : scans 6 x = scans 6 v) :
      scans (orderAt p) x = scans (orderAt p) v :=
    (shift x c _).symm.trans (view_eq (fixed_six (y := v)
      ⟨(wt_step x c 1).trans h,no_tie hp _,(shift x c _).trans e⟩ hc cl) _)
  apply (cutoff (n := p) (k := orderAt p)).mp le_rfl
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with h|h
  · exact pick y h eq
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  exact (pick (flip y) h (eq.trans (view_eq fy 6).symm)).trans (view_eq fy _)

assert_kernel_only inherited
assert_kernel_only symmetry_six
#print axioms symmetry_six

end Closing
end Spectral

end Law

end
end TetraStereo.Four
