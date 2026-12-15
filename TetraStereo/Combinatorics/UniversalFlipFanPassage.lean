import TetraStereo.Combinatorics.UniversalFlipFanInjective
import TetraStereo.Combinatorics.UniversalFlipFanExistence
import TetraStereo.Combinatorics.UniversalFlipFanUniqueMeter

/-!
# What every reversal must pass through

At a flat tip all of its distances to the other tips are forced at
once. The statement survives arbitrary additional restrictions on the
poses. For distinct vertices alone the strict maximum test is complete.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonStrip
variable {J : Type} {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}

theorem Model.flat_spacings (m : Model l L k p) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    {j : J} (flat : orient (p ∘ cell j) = 0) (i : J) :
    ‖p (.inr j) - p (.inr i)‖^2 = k j - k i := by
  obtain ⟨s,hs,h⟩ := m
  have e := ((h j).flat_iff (hl.trans_le hs.1) (hk j)).mp flat
  have tip : p (.inl 0) + p (.inl 1) = p (.inl 2) + p (.inr j) := (h j).flat_tip e
  have d : ‖p (.inl 0) + p (.inl 1) - (p (.inl 2) + p (.inr i))‖^2 =
      4-s-k i := (h i).slack
  rw [tip,add_sub_add_left_eq_sub] at d
  linarith only [d,e]

theorem passage {R : Set ((Fin 3 ⊕ J) → V)} (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (inside : ∀ z ∈ R, Model l L k z)
    (path : JoinedIn R p q) {j : J}
    (opp : orient (p ∘ cell j) * orient (q ∘ cell j) < 0) :
    ∃ z ∈ R, orient (z ∘ cell j) = 0 ∧
      ∀ i, ‖z (.inr j) - z (.inr i)‖^2 = k j - k i := by
  obtain ⟨z,hz,flat⟩ := Tree.must_zero path (cell j) opp
  exact ⟨z,hz,flat,(inside z hz).flat_spacings hl hk flat⟩

theorem uniqueM_correct {xs : List J} {l L : ℚ} {k a b : J → ℚ}
    (ne : xs ≠ []) (full : ∀ i, i ∈ xs) (nodup : xs.Nodup)
    (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Model l L (fun i => k i) p) (hq : Model l L (fun i => k i) q)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (uniqueM xs l L k a b).out = true ↔
      JoinedIn {z | Model l L (fun i => k i) z ∧ Function.Injective z} p q := by
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil xs ne
  letI : Nonempty J := ⟨i⟩
  letI : Finite J := Finite.of_finite_univ ((List.finite_toSet xs).subset fun j _ => full j)
  rw [uniqueM_signs ne full nodup hl hk hp hq ha hb]
  exact (injective_motion (by exact_mod_cast hl) (fun i => by exact_mod_cast hk i)
    hp hq ip iq).symm

assert_kernel_only Model.flat_spacings
assert_kernel_only passage
assert_kernel_only uniqueM_correct
end TetraStereo.Combinatorics.Universal.Flip.Fan
