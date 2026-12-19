import TetraStereo.Combinatorics.UniversalRingReconstructionTags
import TetraStereo.Combinatorics.UniversalRingReconstructionJoint

/-!
# A comparison that can discard the names of every site

For a pair of tables pair up their row tags site by site, then discard
the names. Equality of the resulting sets realizes exactly the comparison
needed by the anonymous group decoder for an injectively tagged probe.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology
noncomputable section
variable {I Y B : Type} {D E : Table I} {S : Set (Table I)}
  {read : Table I → Y} {m : Marking I}

def profile (P Q : Table I) := Set.range (fun i => (tag P i,tag Q i))

theorem profile_iff (sep : Function.Injective (tag E)) (a b c d : Perm I) :
    profile (relabel a E) (relabel b E) = profile (relabel c E) (relabel d E) ↔
    joint (relabel a E) (relabel b E) (relabel c E) (relabel d E) := by
  constructor
  · intro eq
    refine ⟨a⁻¹*c,?_,?_⟩
    · rw [relabel_mul,← mul_assoc,mul_inv_cancel,one_mul]
    rw [relabel_mul]
    have bd : b * (a⁻¹*c) = d := by
      apply Equiv.ext
      intro i
      have mem : (tag (relabel c E) i,tag (relabel d E) i) ∈
          profile (relabel a E) (relabel b E) := by rw [eq]; exact ⟨i,rfl⟩
      obtain ⟨j,t⟩ := mem
      simp only [Prod.mk.injEq,tag_action] at t
      have aj := sep t.1
      simp [← aj]
      exact sep t.2
    rw [bd]
  rintro ⟨g,cg,dg⟩
  rw [← cg,← dg]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨g.symm i,by simp [tag_action]⟩
  rintro ⟨i,rfl⟩
  exact ⟨g i,by simp [tag_action]⟩

theorem profiles_observed (h : Faithful m read) (near : E ∈ cell D)
    (sep : Function.Injective (tag E)) (t : B ≃ cluster read S D E)
    {R : Records B} (full : ∀ x, x ∈ R.items)
    (data : ∀ a b c d, R.same a b c d = true ↔
      profile (t a).val (t b).val = profile (t c).val (t d).val) :
    Observed R (fun b => (t b).val) := by
  have entry (x : B) : ∃ g ∈ stabilizer m D, relabel g E = (t x).val :=
    ((cluster_iff h near _).mp (t x).property).2
  refine ⟨full,fun a b c d => ?_⟩
  rw [data]
  obtain ⟨i,_,ia⟩ := entry a
  obtain ⟨j,_,jb⟩ := entry b
  obtain ⟨k,_,kc⟩ := entry c
  obtain ⟨l,_,ld⟩ := entry d
  dsimp only
  rw [← ia,← jb,← kc,← ld]
  exact profile_iff sep _ _ _ _

theorem profile_reconstruction [Fintype I] (hn : 3 ≤ Fintype.card I) (h : Faithful m read)
    {U : Set (I → V)} (hu : IsOpen U) {p : I → V} (hp : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ table q ∈ cell (table p) ∧ Function.Injective (tag (table q)) ∧
    ∀ (B : Type) (t : B ≃ cluster read (table '' U) (table p) (table q))
      (R : Records B), (∀ x, x ∈ R.items) →
      (∀ a b c d, R.same a b c d = true ↔
        profile (t a).val (t b).val = profile (t c).val (t d).val) →
      ∃ ok : R.Sound, letI := R.decoded ok; Nonempty (B ≃* stabilizer m (table p)) := by
  apply (tagged_near hn hu hp).mono
  rintro q ⟨u,n,s,a⟩
  refine ⟨u,n,s,fun B t R full data => ?_⟩
  exact group_recovered h n (tag_free s) (fun g v => a g v.2) t
    (profiles_observed h n s t full data)

assert_kernel_only profile_iff
assert_kernel_only profiles_observed
assert_kernel_only profile_reconstruction

end
end TetraStereo.Combinatorics.RingBoundary.Recover
