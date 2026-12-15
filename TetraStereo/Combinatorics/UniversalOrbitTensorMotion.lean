import TetraStereo.Combinatorics.UniversalOrbitTensorDecision
import TetraStereo.Combinatorics.UniversalOrbitPuckerComponents
import TetraStereo.Combinatorics.UniversalOrbitTensorThreshold

/-!
# Two exact questions about one ring

A cut between two full poses asks whether a chiral path connects them.
The compiled table has two states. The cut between the two arms of
the very same ring at unit closure has no finite table.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Cardinal
variable {α : Type} [DecidableEq α] [Fintype α] {xs : List α}

theorem two_paths (full : ∀ i, i ∈ xs) (i : α) (f : Formula α)
    (two : ∃ p ∈ domain f, ∃ q ∈ domain f, ¬ JoinedIn (domain f) p q ∧
      ∀ r ∈ domain f, JoinedIn (domain f) p r ∨ JoinedIn (domain f) q r) :
    messages xs xs (reachable xs f i) f = some 2 := by
  obtain ⟨p,hp,q,hq,diff,cover⟩ := two
  let F := future (reachable xs f i)
  have mem (x y) : y ∈ F x ↔ JoinedIn (domain f) x y := reachable_iff full i f x y
  have same {x y} (a : JoinedIn (domain f) x y) : F x = F y := by
    ext z
    rw [mem,mem]
    exact ⟨a.symm.trans,a.trans⟩
  have ne : F p ≠ F q := by
    intro e
    have k := (mem q q).mpr (JoinedIn.refl hq)
    rw [← e] at k
    exact diff ((mem p q).mp k)
  let code : Bool → F '' domain f
    | false => ⟨_,p,hp,rfl⟩
    | true => ⟨_,q,hq,rfl⟩
  have bij : Function.Bijective code := by
    constructor
    · intro x y e
      cases x <;> cases y
      · rfl
      · exact (ne (congrArg Subtype.val e)).elim
      · exact (ne (congrArg Subtype.val e.symm)).elim
      rfl
    rintro ⟨_,v,hv,rfl⟩
    rcases cover v hv with h|h
    · exact ⟨false,Subtype.ext (same h)⟩
    exact ⟨true,Subtype.ext (same h)⟩
  have c := (mk_congr (Equiv.ofBijective code bij)).trans
    (messages_spec (reachable xs f i) f full full)
  rw [mk_fintype,Fintype.card_bool] at c
  cases h : messages xs xs (reachable xs f i) f with
  | none =>
    rw [h] at c
    exact ((natCast_lt_aleph0.trans aleph0_lt_continuum).ne c).elim
  | some n =>
    rw [h] at c
    exact congrArg some (Nat.cast_injective (R := Cardinal) c.symm)

namespace Pentagon
open UniversalStereo Hinge Mirror

def sites := coordinates allSites
def chiral := locusF allSites paired request
def motion := reachable sites chiral (0,0)

theorem motion_states : messages sites sites motion chiral = some 2 := by
  apply two_paths (covers_coordinates allSites sites_full)
  rw [show domain chiral = chiralSpace from locusF_domain sites_full paired request]
  exact two_components

theorem one_ring :
    (programM sites sites motion chiral).out.map List.length = some 2 ∧
    (programM [()] [()] (R 1 1 true) left).out = none := by
  rw [programM_count,motion_states,programM_out,exact_messages]
  exact ⟨rfl,rfl⟩

assert_kernel_only motion_states
assert_kernel_only one_ring
end Pentagon
assert_kernel_only two_paths
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
