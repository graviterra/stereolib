import TetraStereo.Combinatorics.FourLawVIntegral

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

def moved (x : ZMod n → Bool) (i j a : ZMod n) : Bool :=
  if a = i then false else if a = j then true else x a

omit [NeZero n] in
theorem move_eq {i j : ZMod n} (h : Swap x y i j) :
    x j = false ∧ y = moved x i j := by
  have b := h.delta j
  have a := h.delta i
  have ne := h.ne
  have ex : x j = false := by
    cases e : x j <;> first | rfl | norm_num [raw,e,h.yj,ne.symm] at b
  have ey : y i = false := by
    cases e : y i <;> first | rfl | norm_num [raw,e,h.xi,ne] at a
  refine ⟨ex,?_⟩
  funext z
  by_cases u : z = i
  · simp [moved,u,ey]
  by_cases v : z = j
  · simp [moved,v,ne.symm,h.yj]
  simp only [moved,if_neg u,if_neg v]
  have f := h.delta z
  cases e : x z <;> cases g : y z <;> first | rfl | norm_num [raw,u,v,e,g] at f

theorem transport (b z : ZMod n → Bool) (hb : b ∈ blocks x) (hz : z ∈ blocks y)
    {i j} (s : Swap b z i j) :
    ∃ i j, x i = true ∧ x j = false ∧ moved x i j ∈ views y := by
  obtain ⟨⟨m,rfl⟩,_⟩ := blocks_spec.mp hb
  let e := gridPerm m.2 m.1
  obtain ⟨f,eq⟩ := move_eq s
  refine ⟨e i,e j,s.xi,f,common ?_ (block_view hz)⟩
  apply has_view.mpr
  refine ⟨m.2,m.1,Or.inl ?_⟩
  rw [eq]
  funext a
  change moved (place x m) i j a = moved x (e i) (e j) (e a)
  simp only [moved,e.injective.eq_iff]
  rfl

def Local (x : ZMod n → Bool) := ∃ t : ℝ,
  spread x t * ((blocks x).card - (capacity x : ℝ)) < 2 * capacity x

theorem locate (t : Tie6 x y) (h : Local x) (bad : x ∉ views y) :
    ∃ i j, x i = true ∧ x j = false ∧ moved x i j ∈ views y := by
  obtain ⟨v,u⟩ := h
  obtain ⟨b,hb,z,hz,r,e⟩ := one_exchange t bad v u
  obtain ⟨i,j,s⟩ := swapped r e
  exact transport b z hb hz s

assert_kernel_only locate

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
