import TetraStereo.Combinatorics.FourLawXCompetition

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

/-- All nonzero rescalings fixing x about a supplied center. -/
def symmetries (x : Word p) (c : ZMod p) :=
  univ.filter (fun d : ZMod p => d ≠ 0 ∧ rotate (origin x c) d = origin x c)

def fan (x : Word p) (c a : ZMod p) :=
  (symmetries x c).image (fun d => c + (a-c)*d)

variable {c a q d : ZMod p}

theorem sym_flip (x : Word p) (c : ZMod p) :
    symmetries (flip x) c = symmetries x c := by
  ext d
  simp [symmetries,funext_iff,rotate,origin,step,flip]

theorem fan_related (hd : d ∈ symmetries x c) :
    rotate (origin x (c+(a-c)*d)) d = origin x a := by
  funext i
  have h := congrFun (mem_filter.mp hd).2.2 (a-c+i)
  simpa [rotate,origin,step,add_mul,← add_assoc] using h

theorem fan_card (na : ¬ Periodic (origin x a)) (per : Periodic (origin x c)) :
    (fan x c a).card = (symmetries x c).card := by
  have ne : a-c ≠ 0 := sub_ne_zero.mpr fun e => na (e.symm ▸ per)
  exact card_image_of_injective _ fun _ _ h => mul_left_cancel₀ ne (add_left_cancel h)

theorem fan_in (ha : a ∈ ones x) (na : ¬ Periodic (origin x a))
    (per : Periodic (origin x c)) : fan x c a ⊆ (ones x).erase c := by
  intro i hi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
  have neq : a-c ≠ 0 := sub_ne_zero.mpr fun e => na (e.symm ▸ per)
  have ne := mul_ne_zero neq (mem_filter.mp hd).2.1
  refine mem_erase.mpr ⟨by simpa using ne,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have e := congrFun (fan_related (a := a) hd) 0
  simpa [rotate,origin,step,(mem_filter.mp ha).2] using e

theorem fans_disjoint (no : ¬ Related a q x) (c : ZMod p) :
    Disjoint (fan x c a) (fan x c q) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨d,hd,ed⟩ := mem_image.mp hi
  obtain ⟨u,hu,eu⟩ := mem_image.mp hj
  have e := fan_related (a := a) hd
  have f := fan_related (a := q) hu
  rw [ed] at e
  rw [eu] at f
  have nz := (mem_filter.mp hd).2.1
  apply no
  refine ⟨u/d,div_ne_zero (mem_filter.mp hu).2.1 nz,?_⟩
  rw [← e,← f]
  funext j
  simp [rotate,mul_assoc,div_mul_cancel₀ _ nz]

assert_kernel_only sym_flip
assert_kernel_only fans_disjoint
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
