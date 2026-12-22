import TetraStereo.Gaussian.ScalarResolvent

/-!
# Graviterra — the infinite-orbit test in arbitrary arity

A system of equations selecting one tuple from another has no solutions
in a stable arithmetic relation if its input determines all coordinates
and the equation varies over an infinite orbit. Adding the input test
as a comparison at infinity makes the baseline exactly zero.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms

variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  {P : Set (I → V)} [Fintype I] [Fintype J]

private theorem sum_bound (T : Ranks H) (F : Family H U)
    (hp : H.alg.has P) (st : Stable U P) (i o : J → I)
    (v : part (select i) P = {0}) (s : Finset ℕ) :
    (∑ a ∈ s, S.G.d (part (residual i o (U a)) P)) ≤ (Fintype.card J : ℝ) := by
  let R : Option ℕ → (I → V) →+ (J → V) :=
    fun a => a.elim (select i) (fun j => residual i o (U j))
  have t := separated T F i o hp st
  have r : Residual H P R (select i) := by
    refine ⟨hp,?_,t.head,?_⟩
    · rintro (_|a)
      · exact t.head
      exact t.eqns a
    rintro (_|a) (_|b) h
    · exact (h rfl).elim
    · change residual i o (U b) '' part (select i) P = select i '' part (select i) P
      rw [v,zero_map,zero_map]
    · rfl
    exact t.cross a b (fun e => h (congrArg some e))
  have h := charge_sum T r (s.image some) none
  rw [Finset.sum_image (Option.some_injective ℕ).injOn] at h
  change (∑ a ∈ s, (S.G.d (part (residual i o (U a)) P) - S.G.d (part (select i) P))) ≤
    (Fintype.card J : ℝ) at h
  simpa only [v,T.empty,sub_zero] using h

private theorem move (T : Ranks H) {L : V ≃+ V} (hl : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (hs : ∀ u ∈ P, L ∘ u ∈ P)
    {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (e : ∀ x, L (X x) = Y (L x)) (i o : J → I) :
    S.G.d (part (residual i o Y) P) = S.G.d (part (residual i o X) P) := by
  have he : act L.toAddMonoidHom I '' part (residual i o X) P =
      part (residual i o Y) P := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,h⟩,rfl⟩
      refine ⟨hs u hu,(res_zero ..).mpr ?_⟩
      exact fun j => (congrArg L ((res_zero ..).mp h j)).trans (e _)
    rintro w ⟨hw,hg⟩
    obtain ⟨u,hu,rfl⟩ := (stabilized T hl hp hs).symm.subset hw
    refine ⟨u,⟨hu,(res_zero ..).mpr ?_⟩,rfl⟩
    exact fun j => L.injective (((res_zero ..).mp hg j).trans (e _).symm)
  rw [← he]
  exact rank_act T hl (part_has (minus_has T (select_has H.alg o) (map_has hx i)) hp)

theorem free (M : Setup H D C q U) (hp : H.alg.has P)
    (keep : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ u ∈ P, Z ∘ u ∈ P)
    (i o : J → I) (v : part (select i) P = {0}) :
    part (residual i o (U 0)) P = {0} := by
  have F : Family H U := ⟨fun n => M.joint.has (.inr n),
    fun n m => M.joint.commute (.inr n) (.inr m),
    fun n m h => M.joint.sep (.inr n) (.inr m) (Sum.inr_injective.ne h)⟩
  have st : Stable U P := fun n => keep _ (F.has n) (M.keepU n)
  have same (n : ℕ) : S.G.d (part (residual i o (U n)) P) =
      S.G.d (part (residual i o (U 0)) P) := by
    obtain ⟨L,hl,ho,e,_⟩ := M.orbit n
    exact move M.ranks hl hp (keep L.toAddMonoidHom hl ho) (F.has 0) e i o
  by_contra ne
  have pos := M.ranks.strict (bot_has H.alg) (part_has (res_has M.ranks F i o 0) hp)
    (singleton_subset_iff.mpr ⟨H.zero hp,(residual i o (U 0)).map_zero⟩) (Ne.symm ne)
  rw [M.ranks.empty] at pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card J : ℝ) / S.G.d (part (residual i o (U 0)) P))
  have b := sum_bound M.ranks F hp st i o v (Finset.range n)
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  exact (not_lt_of_ge b) ((div_lt_iff₀ pos).mp hn)

#print axioms free

end Graviterra.Shear.OrbitTest
end
