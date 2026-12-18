import TetraStereo.Combinatorics.UniversalMolClarSixMasterGrow

/-! # Flexible input lists before and after a small replacement
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m : ℕ} {S : Finset ℂ}

structure Seed (m : ℕ) (S : Finset ℂ) : Prop where
  above : Above S
  general : Generic S
  size : 2*m ≤ S.card+2
  short : 2*m = S.card+2 → Grow m S

theorem Seed.flex (w : Seed m S) : Flexible m S := by
  apply w.general.flexible w.size
  rcases w.size.eq_or_lt with h|h
  · exact (w.short h).plane
  exact w.general.separate (by omega)

theorem Seed.ready (w : Seed m S) : ∃ r : ℝ, 0 < r ∧
    ∀ q : ℂ, ‖q‖ < r → 0 < q.im → q ∉ S → Generic (insert q S) →
      ∀ t ∈ S, Flexible m (insert q (S.erase t)) := by
  have e (q : ℂ) (a : q ∉ S) (g : Generic (insert q S)) (t : ℂ) (b : t ∈ S) :
      Generic (insert q (S.erase t)) ∧ (insert q (S.erase t)).card = S.card := by
    refine ⟨g.restrict (insert_subset_insert _ (erase_subset _ _)),?_⟩
    rw [card_insert_of_notMem (fun u => a (mem_erase.mp u).2),card_erase_of_mem b]
    have h := card_pos.mpr ⟨t,b⟩
    omega
  rcases w.size.eq_or_lt with h|h
  · obtain ⟨r,d,v⟩ := (w.short h).radius
    refine ⟨r,d,fun q u p a g t b => ?_⟩
    obtain ⟨i,j⟩ := e q a g t b
    exact i.flexible (by omega) (v q u p t b)
  refine ⟨1,one_pos,fun q _ _ a g t b => ?_⟩
  obtain ⟨i,j⟩ := e q a g t b
  exact i.full (by omega)

theorem seed_long (m : ℕ) : ∃ S : Finset ℂ, S.card = 2*m-1 ∧ Seed m S := by
  obtain ⟨S,e,a,g⟩ := start (2*m-1)
  exact ⟨S,e,a,g,by omega,fun _ => by omega⟩

theorem seed_short (p : 0 < m) (h : Grow m S) (b : S.card = 2*m-2) :
    ∃ T : Finset ℂ, T.card = 2*m-2 ∧ Seed m T := by
  obtain ⟨T,s,g,l⟩ := h.generic
  exact ⟨T,s.trans b,l.above,g,by omega,fun _ => l⟩

assert_kernel_only Seed.ready
assert_kernel_only seed_short
end
end TetraStereo.Clar.Six.Master
