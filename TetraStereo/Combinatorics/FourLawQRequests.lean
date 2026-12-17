import TetraStereo.Combinatorics.FourLawQEven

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

abbrev Mode (p : ℕ) := AddChar (Steps p) ℂ

def Active (x : ZMod p → Bool) (s : Mode p) :=
  s ≠ 0 ∧ s (Select.rev p) = 1 ∧ ∃ i, coeff (light 3 x) s i ≠ 0

abbrev Demand (x : ZMod p → Bool) := {s : Mode p // Active x s}

/-- At a visible frequency use the pair channel. Only at a blind frequency
is a different channel needed. -/
def probeAt (x : ZMod p → Bool) (s : Demand x) : Channel p 3 :=
  if coeff (light 3 x) s.val (anchor p) = 0 then Classical.choose s.property.2.2
  else anchor p

theorem live (s : Demand x) : coeff (light 3 x) s.val (probeAt x s) ≠ 0 := by
  unfold probeAt
  split
  · exact Classical.choose_spec s.property.2.2
  assumption

theorem use_pair (s : Demand x) : probeAt x s ≠ anchor p ↔ Blind x s.val := by
  have e : Blind x s.val ↔ coeff (light 3 x) s.val (anchor p) = 0 := by
    rw [prime_blind,and_iff_right s.property.1,and_iff_right s.property.2.1]
    rfl
  rw [e]
  constructor
  · intro h
    by_contra z
    exact h (if_neg z)
  intro h eq
  exact live s (by rw [eq];exact h)

def request (x y : ZMod p → Bool) (s : Demand x) : ℂ :=
  coeff (light 3 x) s.val (probeAt x s) / coeff (light 3 y) s.val (probeAt x s)

theorem serves (t : Tie6 x y) (s : Demand x) (a : Steps p) :
    s.val a = request x y s ↔ ∀ j, coeff (light 3 x) s.val j =
      s.val a * coeff (light 3 y) s.val j := by
  have nz := mt (shared t s.val (probeAt x s)).mpr (live s)
  rw [request,eq_div_iff nz]
  exact ⟨fun h j => pin_channel t _ _ j _ h.symm (live s),fun e => (e _).symm⟩

theorem all_requests (hp : Odd p) (t : Tie6 x y) :
    x ∈ views y ↔ ∃ a : Steps p, ∀ s : Demand x, s.val a = request x y s := by
  constructor
  · intro v
    obtain ⟨b,h⟩ := from_view t v
    exact ⟨-b,fun s => (serves t s _).mpr (h _)⟩
  rintro ⟨a,h⟩
  refine from_even hp (-a) fun s he i => ?_
  rw [neg_neg]
  by_cases z : s = 0
  · subst s
    rw [AddChar.zero_apply,one_mul]
    simpa [spectrum] using (Select.outer t).relation [(0,i)] (by simp) (by simp [modes])
  by_cases nz : coeff (light 3 x) s i = 0
  · rw [nz,(shared t s i).mp nz,mul_zero]
  let u : Demand x := ⟨s,z,he,i,nz⟩
  exact (serves t u _).mp (h u) i

assert_kernel_only use_pair
assert_kernel_only all_requests

end Fold
end Spectral

end Law

end
end TetraStereo.Four
