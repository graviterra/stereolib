import TetraStereo.Combinatorics.UniversalMolClarPhysicalFixed50

/-! # The 50-spin menu and optimal supplements to the Z table

The 39 supplemental events use X at
R12,R19, both positive. Even marginal reports with arbitrary
subsets of observed spins cannot reduce the count.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product Patch50
open scoped Classical ComplexConjugate
noncomputable section

theorem ticket_z50 (j : Fin 90046) : axes (ticket (.inl j)) = fun _ => false := by
  funext i
  simp [axes,two_settings]

theorem extra50 (k : Fin 39) (i : Sites Idx) :
    (ticket (.inr k)).y i = 0 ↔ (i = .inr 12 ∨ i = .inr 19) := by
  simp [two_settings]

theorem ticket_x50 (k : Fin 39) :
    axes (ticket (.inr k)) = rightPair 12 19 ∧
    outcome (ticket (.inr k)) (.inr 12) = false ∧
    outcome (ticket (.inr k)) (.inr 19) = false :=
  ⟨pair_axes (extra50 k),pair_positive rfl (extra50 k)⟩

def menu50 (j : Tickets) := effect (setting (axes (ticket j)) (outcome (ticket j)))

theorem menu_complete50 : Complete G.edge menu50 :=
  (panel Patch50.chart ticket).mpr Patch50.complete

theorem repair50 {r s} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}
    (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (z : SameZ A B)
    (u : ∀ k : Fin 39, read A (menu50 (.inr k)) = read B (menu50 (.inr k))) :
    Tables A B := by
  apply menu_complete50 _ _ _ _ ha ma hb mb
  rintro (j|k)
  · rw [menu50,ticket_z50,computational,Quantum.read,Quantum.read,pair_single,pair_single,z]
  · exact u k

theorem least50 {T : Type*} [Fintype T] (S : T → Finset (Sites Idx)) (a z : T → Bits Idx)
    (h : Complete G.edge (fun i => marginal (S i) (a i) (z i))) :
    90085 ≤ Fintype.card T := by
  have d := marginal_lower Patch50.chart S a z h
  rw [Patch50.count] at d
  exact d

theorem needed50 {T : Type*} [Fintype T] (S : T → Finset (Sites Idx)) (a z : T → Bits Idx)
    (k : ∀ (r s) (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s),
      Support.Drawn G.edge A → read A eye = 1 → Support.Drawn G.edge B → read B eye = 1 →
      SameZ A B →
      (∀ i, read A (marginal (S i) (a i) (z i)) = read B (marginal (S i) (a i) (z i))) →
      Tables A B) :
    39 ≤ Fintype.card T := by
  apply Patch50.needed (L := fun i => partialLaw (S i) (a i) (z i))
  intro p q hp hq obs same
  obtain ⟨r,A,ha,ma,rfl⟩ := realizes hp
  obtain ⟨s,B,hb,mb,rfl⟩ := realizes hq
  apply (tables_iff Patch50.chart ha ma hb mb).mp
  apply k _ _ _ _ ha ma hb mb (same_z.mpr obs)
  intro i
  rw [partial_read,partial_read,same]

assert_kernel_only ticket_z50
assert_kernel_only ticket_x50
assert_kernel_only menu_complete50
assert_kernel_only repair50
assert_kernel_only least50
assert_kernel_only needed50
end
end TetraStereo.Clar.Physical
