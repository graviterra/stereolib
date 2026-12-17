import TetraStereo.Combinatorics.UniversalMolResonanceReadSpin

/-!
# A spin string identifying a single allowed perfect matching

Contract a matching P by labelling each right site with its left partner.
An alternative matching is then a permutation f of the contracted sites
following allowed arcs. At each deletion choose a vertex with at most
one other successor or at most one other predecessor. In reverse order
colour it opposite to that neighbour. Every colour-preserving allowed
permutation must fix each deleted vertex successively.

The resulting amplitude coordinate reads one coefficient even for
signed sums. The conclusion concerns the expansion within the specified
set of allowed pairings only.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
open Equiv Finset
variable {I : Type*} (R : I → I → Prop)

def Peelable : Prop := ∀ s : Finset I, s.Nonempty → ∃ x ∈ s, ∃ y : I,
  (∀ j ∈ s, j ≠ x → R x j → j = y) ∨ (∀ j ∈ s, j ≠ x → R j x → j = y)

variable [DecidableEq I]

theorem colour (h : Peelable R) (s : Finset I) :
    ∃ z : I → Bool, ∀ f : Perm I, (∀ i, f i ≠ i → i ∈ s) →
      (∀ i, R i (f i)) → (∀ i, z i = z (f i)) → ∀ i, f i = i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,y,thin⟩ := h s hs
      obtain ⟨z,hz⟩ := ih _ (Finset.erase_ssubset hx)
      let t := fun i => if i = x then !(z y) else z i
      refine ⟨t,?_⟩
      intro f moved edge same
      have diff (j : I) (ne : j ≠ x) (eq : j = y) : t x ≠ t j := by
        subst j
        simp [t,ne]
      have fixed : f x = x := by
        by_contra ne
        rcases thin with out | indeg
        · have mem := moved (f x) (f.injective.ne ne)
          exact diff (f x) ne (out _ mem ne (edge x)) (same x)
        have ne' : f.symm x ≠ x := by
          intro e
          exact ne ((congrArg f e.symm).trans (f.apply_symm_apply x))
        have mem := moved (f.symm x) (by rw [f.apply_symm_apply]; exact ne'.symm)
        have left := edge (f.symm x)
        have eq := same (f.symm x)
        rw [f.apply_symm_apply] at left eq
        exact diff _ ne' (indeg _ mem ne' left) eq.symm
      apply hz f _ edge
      · intro i
        by_cases e : i = x
        · rw [e,fixed]
        have en : f i ≠ x := fun u => e (f.injective (u.trans fixed.symm))
        simpa [t,e,en] using same i
      intro i ne
      exact mem_erase.mpr ⟨fun e => ne (e.symm ▸ fixed),moved i ne⟩
    refine ⟨fun _ => false,fun f moved _ _ i => ?_⟩
    exact Classical.byContradiction fun ne => hs ⟨i,moved i ne⟩

variable [Fintype I] (E : I → I → Prop)

def contract (P : Perm I) (i j : I) := E (P.symm i) j

def Allowed (P : Perm I) : Prop := ∀ i, E i (P i)

omit [Fintype I] [DecidableEq I] in
theorem contract_allowed (P : Perm I) (h : Allowed E P) (i : I) : contract E P i i := by
  simpa [contract] using h (P.symm i)

theorem isolate (P : Perm I) (h : Peelable (contract E P)) :
    ∃ z : I → Bool, ∀ Q : Perm I, Allowed E Q → z ∘ P = z ∘ Q → Q = P := by
  obtain ⟨z,hz⟩ := colour _ h univ
  refine ⟨z,fun Q allowed eq => ?_⟩
  have fix := hz (P.symm.trans Q) (fun i _ => mem_univ i) (fun i => allowed (P.symm i))
    (fun i => by simpa using congrFun eq (P.symm i))
  exact Equiv.ext (fun i => by simpa using fix (P i))

variable {T : Type*} [Fintype T] (P : T → Perm I)

theorem coefficient (allowed : ∀ t, Allowed E (P t)) (inj : Function.Injective P)
    (t : T) (h : Peelable (contract E (P t))) :
    ∃ z : I → Bool, ∀ a : T → ℝ,
      (∑ u, a u * amp (P u) z (z ∘ P t)) =
        a t * (-1 : ℝ) ^ (univ.filter fun i => z i).card := by
  obtain ⟨z,hz⟩ := isolate E (P t) h
  refine ⟨z,fun a => ?_⟩
  rw [sum_eq_single t]
  · simp [amp]
  · intro u _ ne
    have diff : z ∘ P t ≠ z ∘ P u := fun eq => ne (inj (hz _ (allowed u) eq))
    simp [amp,diff]
  simp

theorem unique (allowed : ∀ t, Allowed E (P t)) (inj : Function.Injective P)
    (h : ∀ t, Peelable (contract E (P t))) (a b : T → ℝ)
    (same : ∀ z w, (∑ u, a u * amp (P u) z w) = ∑ u, b u * amp (P u) z w) :
    a = b := by
  funext t
  obtain ⟨z,hz⟩ := coefficient E P allowed inj t (h t)
  have eq := same z (z ∘ P t)
  rw [hz a,hz b] at eq
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) eq

assert_kernel_only colour
assert_kernel_only contract_allowed
assert_kernel_only isolate
assert_kernel_only coefficient
assert_kernel_only unique
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
