import TetraStereo.Combinatorics.UniversalMolClarCornerLists

/-! # From bounded anchored lists to sharp probability statements -/
namespace TetraStereo.Clar
open Columns MvPolynomial Matching Finset Frame
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {x : Bits I}
  {f : Poly (Sites I)} {n : ℕ}

theorem ZBound.sharp (bound : ZBound E n) (s : Sharp E n) : CornerSharp E n := by
  constructor
  · intro p h np
    have t := Columns.thin h
    obtain ⟨x,nx⟩ := anchor_exists t np
    have eq : SameCorners (scaleAt x p) p := (scalar_born t np _ (inv_ne_zero nx)).corners
    obtain ⟨S,k,spec⟩ := bound x _ (scaleBased nx) (.scale _ h)
    refine ⟨S,k,fun _ hp _ hq => based_injective ((spec _).mp hp).1 ((spec _).mp hq).1,?_,?_⟩
    · intro g hg
      obtain ⟨b,m,u⟩ := (spec _).mp hg
      exact ⟨m,b.ne,u.link eq⟩
    intro q hq nq e
    have nz := e.flip.nz t nx
    have v : SameCorners (scaleAt x q) q :=
      (scalar_born (Columns.thin hq) nq _ (inv_ne_zero nz)).corners
    refine ⟨scaleAt x q,(spec _).mpr ⟨scaleBased nz,.scale _ hq,v.link (e.link eq.flip)⟩,
      eval (pt x) q,nz,?_⟩
    rw [scaleAt,←mul_assoc,←map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
  · obtain ⟨S,k,h,e⟩ := s.2
    have m (p) (hp : p ∈ S) := (h p hp).2.2.some.bond (h p hp).1
    exact ⟨S,k,fun p hp => ⟨m p hp,(h p hp).2.1⟩,fun p hp q hq =>
      ⟨(e p hp q hq).1.corners,(e p hp q hq).2⟩⟩

theorem ZBound.count (bound : ZBound E n) (x : Bits I) (p : Bits I → ℝ) :
    ∃ T : Finset (space E), (T : Set (space E)) = fiber (space E) x p ∧ T.card ≤ 2^n := by
  by_cases k : (fiber (space E) x p).Nonempty
  · obtain ⟨v,vx,vp⟩ := k
    obtain ⟨a,ea⟩ := v.property
    have e := (wave_eval a).trans ea
    have ha : Based (pt x) (wave a) := (congrFun e x).trans vx
    obtain ⟨S,sz,spec⟩ := bound x _ ha (wave_in a)
    let conv (g : S) : space E := ⟨outcomes g.val,
      (outcomes_iff _ (Columns.thin ((spec _).mp g.property).2.1)).mpr
        ((spec _).mp g.property).2.1⟩
    refine ⟨univ.image conv,?_,(card_image_le.trans (by simpa using sz))⟩
    ext y
    rw [mem_coe,mem_image]
    constructor
    · rintro ⟨g,_,rfl⟩
      obtain ⟨b,_,h⟩ := (spec g.val).mp g.property
      refine ⟨b,?_⟩
      change probability (outcomes g.val) = _
      rw [←vp,←e]
      funext z;rw [reading,reading,h]
    · rintro ⟨b,h⟩
      obtain ⟨t,et⟩ := y.property
      have u := (wave_eval t).trans et
      have k : SameCorners (wave t) (wave a) := by
        intro z;rw [←reading,←reading,u,e,h,vp]
      exact ⟨⟨_,(spec _).mpr ⟨(congrFun u x).trans b,wave_in t,k⟩⟩,mem_univ _,Subtype.ext u⟩
  exact ⟨∅,by rw [coe_empty,Set.not_nonempty_iff_eq_empty.mp k],by simp⟩

theorem ZBound.finite (bound : ZBound E n) : Ear.FiniteFibers E := by
  intro x p
  obtain ⟨T,e,_⟩ := bound.count x p
  exact e ▸ T.finite_toSet

assert_kernel_only ZBound.sharp
assert_kernel_only ZBound.count
assert_kernel_only ZBound.finite
end
end TetraStereo.Clar
