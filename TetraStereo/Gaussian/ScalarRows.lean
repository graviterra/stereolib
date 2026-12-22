import TetraStereo.Gaussian.ScalarTransport
import TetraStereo.Gaussian.ScalarSquare

/-!
# Graviterra — one finite observation has countably many exceptions

A shared injective sequence of comparison maps joins two commuting
families. One family contains an infinite orbit over the other family.
The square argument now gives the exchange at every candidate outside
a countable set, for this observation.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal ScalarSquare
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {n : ℕ}

def mix (C : E → V →+ V) (q : ℕ → E) (U : ℕ → V →+ V) :
    ℕ ⊕ ℕ → V →+ V := Sum.elim (C ∘ q) U

/-- An orbit in the stabilizer of the old observations and ordinary scalars.
All conditions concern the original operators and basic arithmetic ranks.
No agreement of scalar observations is assumed. -/
structure Setup (H : Ambient S) (D : Old V) (C : E → V →+ V) (q : ℕ → E)
    (U : ℕ → V →+ V) : Prop where
  ranks : Ranks H
  old : InAmbient H D
  inj : Injective q
  ordinary : Family H C
  joint : Family H (mix C q U)
  commute : ∀ c i x, C c (U i x) = U i (C c x)
  keepC : ∀ c, Preserves D (C c)
  keepU : ∀ i, Preserves D (U i)
  orbit : ∀ i, ∃ L : V ≃+ V, H.alg.has (ScalarTerms.graph L) ∧ Preserves D L ∧
    (∀ x, L (U 0 x) = U i (L x)) ∧ ∀ c x, L (C c x) = C c (L x)

variable (M : Setup H D C q U) {P : Set (Sorts Unit n → V)}

include M in
theorem outer (hp : D.has P) (c : E) (m : ℕ) :
    (∑ j ∈ Finset.range m, |value S P (C (q j)) (C c) - value S P (U 0) (C c)|)
      ≤ 2 * (n : ℝ) ∧
    (∑ j ∈ Finset.range m, |value S P (C c) (C (q j)) - value S P (C c) (U 0)|)
      ≤ 2 * (n : ℝ) := by
  have s : Stable (mix C q U) P := by
    rintro (i|i)
    · exact M.keepC (q i) hp
    exact M.keepU i hp
  have comm (a : ℕ ⊕ ℕ) (x : V) :
      C c (mix C q U a x) = mix C q U a (C c x) := by
    cases a with
    | inl i => exact M.ordinary.commute c (q i) x
    | inr i => exact M.commute c i x
  obtain ⟨h₁,h₂⟩ := both M.ranks M.joint (M.old hp) s (M.ordinary.has c) comm
  have eq (i : ℕ) :
      value S P (U i) (C c) = value S P (U 0) (C c) ∧
      value S P (C c) (U i) = value S P (C c) (U 0) := by
    obtain ⟨L,hl,hpL,hu,hc⟩ := M.orbit i
    have hu0 : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
    exact ⟨transport M.ranks hl (M.old hp) (hpL hp) hu0 (M.ordinary.has c) hu (hc c),
      transport M.ranks hl (M.old hp) (hpL hp) (M.ordinary.has c) hu0 (hc c) hu⟩
  exact ⟨Budget.sequence (h₁.orbit Sum.inr Sum.inr_injective (fun i => (eq i).1))
      Sum.inl Sum.inl_injective m,
    Budget.sequence (h₂.orbit Sum.inr Sum.inr_injective (fun i => (eq i).2))
      Sum.inl Sum.inl_injective m⟩

include M in
theorem one_exceptional (hp : D.has P) :
    {c | value S P (U 0) (C c) ≠ value S P (C c) (U 0)}.Countable := by
  letI : Nonempty E := ⟨q 0⟩
  have hh (j : ℕ) := both M.ranks M.ordinary (M.old hp)
    (fun a => M.keepC a hp) (M.ordinary.has (q j)) (M.ordinary.commute (q j))
  choose u hu using fun j => (hh j).2
  choose v hv using fun j => (hh j).1
  have hx := exceptional (fun j c => value S P (C (q j)) (C c)) u
    (fun _ => 2 * (n : ℝ)) hu
  have hy := exceptional (fun j c => value S P (C c) (C (q j))) v
    (fun _ => 2 * (n : ℝ)) hv
  apply (hx.union hy).mono
  intro c hc
  by_contra h
  apply hc
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M hp c m).1)
    (fun m => (outer M hp c m).2)
  · intro j m
    have he : value S P (C (q j)) (C c) = u j := by
      by_contra ne
      exact h (Or.inl ⟨j,ne⟩)
    rw [he]
    exact Budget.sequence (hu j) q M.inj m
  intro j m
  have he : value S P (C c) (C (q j)) = v j := by
    by_contra ne
    exact h (Or.inr ⟨j,ne⟩)
  rw [he]
  exact Budget.sequence (hv j) q M.inj m

#print axioms outer
#print axioms one_exceptional

end Graviterra.ScalarTable
end
