import TetraStereo.Gaussian.HatArithmeticComplement

/-!
# Graviterra — mutual reachability equals automorphic equivalence

In a split module over a commutative local ring, two finite tuples in
each other's endomorphism orbits lie in a single automorphism orbit.
The proof uses a pivot of minimal scalar value. Carry its primitive
factor by an invertible rank-one modification, apply induction to the
complement, then lift by a triangular automorphism.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

theorem Split.mutual (H : Split R V) (s : Finset I) (x y : I → V)
    (f g : Module.End R V) (hf : ∀ i ∈ s, f (x i) = y i) (hg : ∀ i ∈ s, g (y i) = x i) :
    ∃ E : V ≃ₗ[R] V, ∀ i ∈ s, E (x i) = y i := by
  classical
  induction s using Finset.strongInductionOn generalizing V with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨LinearEquiv.refl R V,fun i hi => (Finset.notMem_empty i hi).elim⟩
    choose a u l h hl using fun i => H.piece (x i)
    obtain ⟨j,hj,hm⟩ := s.exists_min_image (fun i => H.value (a i)) hs
    have hdiv (i) (hi : i ∈ s) : a j ∣ a i := H.detects _ _ (hm i hi)
    by_cases hz : a j = 0
    · refine ⟨LinearEquiv.refl R V,fun i hi => ?_⟩
      have ha := hdiv i hi
      rw [hz,zero_dvd_iff] at ha
      change x i = y i
      rw [← hf i hi,h i,ha,zero_smul,map_zero]
    obtain ⟨p,E,hp,he⟩ := align f g (l j) (u := u j) hz
      (by rw [← h j,hl j]) (by rw [← h j,hf j hj,hg j hj])
    let v := u j
    let F := E.symm.toLinearMap.comp f
    let G := g.comp E.toLinearMap
    let z := fun i => E.symm (y i)
    have hf' (i) (hi : i ∈ s) : F (x i) = z i := congrArg E.symm (hf i hi)
    have hg' (i) (hi : i ∈ s) : G (z i) = x i := by
      change g (E (E.symm (y i))) = x i
      rw [E.apply_symm_apply,hg i hi]
    have fx : F (a j • v) = a j • v := by
      change E.symm (f (a j • u j)) = _
      rw [← he,E.symm_apply_apply]
    have gx : G (a j • v) = a j • v := by
      change g (E (a j • u j)) = _
      rw [he,← h j,hf j hj,hg j hj,h j]
    have px (i) (hi : i ∈ s) : a j ∣ p (x i) := by
      rw [h i,map_smul,smul_eq_mul]
      exact (hdiv i hi).mul_right _
    have pz (i) (hi : i ∈ s) : a j ∣ p (z i) := by
      rw [← hf' i hi,h i,map_smul,map_smul,smul_eq_mul]
      exact (hdiv i hi).mul_right _
    let q := perpendicular p v hp
    let K := H.retract (LinearMap.ker p).subtype q (perp_id p v hp)
    have df (i) (hi : i ∈ s) : lower p v hp F (q (x i)) = q (z i) :=
      (lower_apply p v hp F fx _ (px i hi)).trans (congrArg q (hf' i hi))
    have dg (i) (hi : i ∈ s) : lower p v hp G (q (z i)) = q (x i) :=
      (lower_apply p v hp G gx _ (pz i hi)).trans (congrArg q (hg' i hi))
    obtain ⟨L,hL⟩ := ih _ (Finset.erase_ssubset hj) K (q ∘ x) (q ∘ z)
      (lower p v hp F) (lower p v hp G)
      (fun i hi => df i (Finset.mem_of_mem_erase hi))
      (fun i hi => dg i (Finset.mem_of_mem_erase hi))
    refine ⟨(restore p v hp F L).trans E,fun i hi => ?_⟩
    have hq : L (q (x i)) = q (F (x i)) := by
      by_cases e : i = j
      · subst i
        rw [h j,fx,show q (a j • u j) = 0 from perp_line p v hp _,map_zero]
      rw [hf' i hi]
      exact hL i (Finset.mem_erase.mpr ⟨e,hi⟩)
    change E (restore p v hp F L (x i)) = y i
    rw [restore_apply p v hp F fx L _ (px i hi) hq,hf' i hi]
    exact E.apply_symm_apply _

variable [Fintype I]

theorem Split.tuple (H : Split R V) (x y : I → V) :
    (∃ E : V ≃ₗ[R] V, E ∘ x = y) ↔
      (∃ f : Module.End R V, f ∘ x = y) ∧ ∃ g : Module.End R V, g ∘ y = x := by
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨⟨E.toLinearMap,rfl⟩,⟨E.symm.toLinearMap,funext fun i => E.symm_apply_apply (x i)⟩⟩
  rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
  obtain ⟨E,hE⟩ := H.mutual Finset.univ x y f g (fun i _ => congrFun hf i) (fun i _ => congrFun hg i)
  exact ⟨E,funext fun i => hE i (Finset.mem_univ _)⟩

theorem Split.automorphism (H : Split R V) (t : Tests R V) (x y : I → V) :
    (∃ E : V ≃ₗ[R] V, E ∘ x = y) ↔ ∀ a : I → R, row x a = 0 ↔ row y a = 0 := by
  rw [H.tuple,t.orbit,t.orbit]
  exact ⟨fun h a => ⟨h.1 a,h.2 a⟩,fun h => ⟨fun a => (h a).mp,fun a => (h a).mpr⟩⟩

#print axioms Split.mutual
#print axioms Split.tuple
#print axioms Split.automorphism

end Graviterra.Hat.Arithmetic.Extension
