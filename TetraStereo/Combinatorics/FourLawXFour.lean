import TetraStereo.Combinatorics.FourLawXFans

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

def Stalled (x : Word p) := ¬ (Wins x ∨ Wins (flip x))

theorem stalled_flip (h : Stalled x) : Stalled (flip x) := by
  have e : flip (flip x) = x := by funext i;simp [flip]
  rwa [Stalled,e,or_comm]

theorem two_fans (fail : Stalled x) (c : ZMod p) (per : Periodic (origin x c)) :
    2*(symmetries x c).card ≤ ((ones x).erase c).card := by
  have h : ¬ SingleClass x := fun w => fail (from_class (fun _ => w))
  unfold SingleClass at h
  push Not at h
  obtain ⟨a,ha,q,hq,na,nq,no⟩ := h
  have l := card_le_card
    (union_subset (fan_in ha na per) (fan_in hq nq per))
  rw [card_union_of_disjoint (fans_disjoint no c),fan_card na per,fan_card nq per] at l
  simpa only [two_mul] using l

theorem four_fans (fail : Stalled x) (c : ZMod p) :
    4*(symmetries x c).card ≤ p-1 := by
  have h : 13 < p := lt_of_not_ge (fun hp => fail (through_thirteen hp x))
  by_cases per : Periodic (origin x c)
  · have per' : Periodic (origin (flip x) c) := by
      obtain ⟨d,hd,nd,e⟩ := per
      refine ⟨d,hd,nd,?_⟩
      funext i
      exact congrArg Bool.not (congrFun e i)
    have u := two_fans fail c per
    have v := two_fans (stalled_flip fail) c per'
    rw [sym_flip] at v
    have s : Disjoint ((ones x).erase c) ((ones (flip x)).erase c) := by
      rw [disjoint_left]
      intro i hi hj
      simp [ones,flip] at hi hj
      simp_all
    have sub : (ones x).erase c ∪ (ones (flip x)).erase c ⊆ univ.erase c := by
      intro i hi
      simp only [mem_union,mem_erase,mem_univ] at hi ⊢
      tauto
    have e := card_le_card sub
    rw [card_union_of_disjoint s,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at e
    omega
  have sub : symmetries x c ⊆ {1} := by
    intro d hd
    obtain ⟨_,ne,eq⟩ := mem_filter.mp hd
    exact mem_singleton.mpr (by_contra fun ng => per ⟨d,ne,ng,eq⟩)
  have z := card_le_card sub
  rw [card_singleton] at z
  omega

theorem large_symmetry (c : ZMod p) (h : p-1 < 4*(symmetries x c).card) :
    Wins x ∨ Wins (flip x) :=
  by_contra fun fail => h.not_ge (four_fans fail c)

assert_kernel_only two_fans
assert_kernel_only four_fans
assert_kernel_only large_symmetry
#print axioms four_fans
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
