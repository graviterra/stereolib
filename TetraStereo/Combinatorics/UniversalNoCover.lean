import TetraStereo.Combinatorics.UniversalHybrid

/-!
# Outside the six-ring solver

A polygon graph has no link, even when it is itself a six-cycle. The
first link already requires a site with three distinct neighbours.
-/

namespace TetraStereo.Combinatorics.Universal.NoCover

open HexagonCage HexagonStrip

variable {n : ℕ}

def next (i j : Fin n) : Prop := i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)

def bond (i j : Fin n) : Prop := next i j ∨ next j i

instance : DecidableRel (@bond n) := fun i j => by unfold bond next; infer_instance

theorem symm {i j : Fin n} (h : bond i j) : bond j i := h.symm

theorem degree (i j k l : Fin n) (hj : bond i j) (hk : bond i k) (hl : bond i l) :
    j = k ∨ j = l ∨ k = l := by
  unfold bond next at *
  omega

theorem no_link (l : Link (Fin n)) : ¬ Legal bond l := by
  cases l with
  | two r w d y =>
    simp only [Legal,Link.src,Link.dst]
    rintro ⟨h,k,ne,_⟩
    have hn := h.nodup
    have kn := k.nodup
    simp [Ring.sites] at hn kn
    have := degree r.a r.x r.u w (symm h.xa) h.au k.au
    grind
  | three r w y =>
    simp only [Legal,Link.src,Link.dst]
    rintro ⟨h,k,ne,_⟩
    have hn := h.nodup
    have kn := k.nodup
    simp [Ring.sites] at hn kn
    have := degree r.x r.a r.b w h.xa (symm h.bx) (symm k.bx)
    grind

theorem no_cover : ¬ ∃ t : Plan (Fin n), Cover bond t := by
  rintro ⟨t,c⟩
  exact no_link t.first (c.ready.legal _ (by simp [Plan.links]))

theorem unsupported {p : Fin n → V} {hands : List (Hand (Fin n))}
    (m : Model bond hands p) (capped : Bool) :
    fast bond (List.finRange n) hands capped = none :=
  (fast_none_iff _ _ _ _ List.mem_finRange).mpr (.inr ⟨m.girth symm,no_cover⟩)

def ring14 : Fin 14 → P := ![(0,0,0),(1,1,1),(0,2,2),(1,3,3),(0,4,4),(-1,5,3),
  (0,6,2),(-1,7,1),(-2,6,0),(-1,5,-1),(-2,4,-2),(-1,3,-3),(0,2,-2),(-1,1,-1)]

set_option maxHeartbeats 4000000 in
theorem carbon : HexagonCage.accepts bond [] ring14 = true := by decide +kernel

assert_kernel_only no_cover
assert_kernel_only unsupported
assert_kernel_only carbon

end TetraStereo.Combinatorics.Universal.NoCover
