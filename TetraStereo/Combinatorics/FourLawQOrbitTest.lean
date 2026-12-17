import TetraStereo.Combinatorics.FourLawQRequests

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

theorem related (h : Tie6 x y) (s t : Demand x) {u : ℕ}
    (hu : u.Coprime (Fintype.card (Steps p))) (e : u • s.val = t.val)
    {a : Steps p} (ht : t.val a = request x y t) :
    s.val a = request x y s := by
  let D := fun (v : Steps p) (i : Channel p 3) => light 3 x v i - light 3 y (-a+v) i
  have rat : Rational D := by
    intro v i
    obtain ⟨r,hr⟩ := light_rat 3 x v i
    obtain ⟨q,hq⟩ := light_rat 3 y (-a+v) i
    exact ⟨r-q,by unfold D;rw [hr,hq,Rat.cast_sub]⟩
  have link (v : Demand x) (i) : coeff D v.val i =
      coeff (light 3 x) v.val i - v.val a * coeff (light 3 y) v.val i := by
    change ∑ z, v.val z * (light 3 x z i - light 3 y (-a+z) i) = _
    simp_rw [mul_sub]
    rw [sum_sub_distrib,coeff_translate,neg_neg]
    rfl
  apply (serves h s a).mpr
  intro i
  by_contra bad
  have nz := rat.unit s.val i hu (by rw [link];exact sub_ne_zero.mpr bad)
  rw [e,link,(serves h t a).mp ht i,sub_self] at nz
  exact nz rfl

def Covers (C : Finset (Demand x)) :=
  ∀ s : Demand x, ∃ t ∈ C, ∃ u : ℕ,
    u.Coprime (Fintype.card (Steps p)) ∧ u • s.val = t.val

def Compatible (x y : ZMod p → Bool) (C : Finset (Demand x)) :=
  ∀ T : Finset (Demand x), T ⊆ C → T.card ≤ 2 →
    ∃ a : Steps p, ∀ s ∈ T, s.val a = request x y s

theorem full_cover : Covers (x := x) univ := by
  intro s
  exact ⟨s,mem_univ _,1,Nat.coprime_one_left _,one_smul _ _⟩

/-- For any aligned six-site tie, test just one scalar channel per orbit.
Every subsystem of size at most two must have a common rescaling. -/
theorem two_requests (hp : Odd p) (h : Tie6 x y) (C : Finset (Demand x)) (cov : Covers C) :
    x ∈ views y ↔ Compatible x y C := by
  rw [all_requests hp h]
  constructor
  · rintro ⟨a,ha⟩ T _ _
    exact ⟨a,fun s _ => ha s⟩
  intro ok
  let J := {s : Demand x // s ∈ C}
  let S := fun i : J => i.val.val
  let c := fun i : J => request x y i.val
  have small (T : Finset J) (sz : T.card ≤ 1+1) :
      ∃ a : Steps p, ∀ i ∈ T, S i a = c i := by
    obtain ⟨a,ha⟩ := ok (T.image Subtype.val)
      (by intro s hs;obtain ⟨j,_,rfl⟩ := mem_image.mp hs;exact j.property)
      (card_image_le.trans sz)
    exact ⟨a,fun i hi => ha i.val (mem_image_of_mem _ hi)⟩
  obtain ⟨a,ha⟩ := helly additive_cyclic S c small univ
  refine ⟨a,fun s => ?_⟩
  obtain ⟨t,ht,u,hu,e⟩ := cov s
  exact related h s t hu e (ha ⟨t,ht⟩ (mem_univ _))

assert_kernel_only two_requests
#print axioms two_requests

end Fold
end Spectral

end Law

end
end TetraStereo.Four
