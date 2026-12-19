import TetraStereo.Combinatorics.UniversalRingNetworkGridEmbed

/-!
# One shape cannot separate the same two nonisomorphic colourings

More generally, for any abelian central candidate group, agreement on
ordinary readings for a shape and its copies already implies agreement
on every joint query confined to those copies and the centre.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Set Universal.Choice.Orbit Equiv Recover Flex
variable {I : Type} {bond : I → I → Prop} {p : I → V}
  {D : Table I} {X : Set (Table I)} {m n : Marking I}

private theorem abelian_transfer
    (ab : ∀ g ∈ candidates bond p, ∀ h ∈ candidates bond p, Commute g h)
    (d : D ∈ family bond (table p))
    (copies : ∀ g ∈ candidates bond p, relabel g D ∈ X)
    (only : ∀ F ∈ X, F = table p ∨ ∃ g ∈ candidates bond p, relabel g D = F)
    (hm : Marks bond m) (hn : Marks bond n)
    (same : concordant X (orbit m) (orbit n))
    {R : Set (Table I × Table I)} (inc : R ⊆ X ×ˢ X) :
    common m R → common n R := by
  have cellX (F) (h : F ∈ X) : F ∈ cell (table p) := by
    rcases only F h with rfl|⟨g,hg,rfl⟩
    · exact center _
    exact (copy_mem d hg).1
  rintro ⟨g,hg,eq⟩
  rcases R.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · exact ⟨1,⟨fun _ => rfl,fun _ _ => rfl⟩,by simp⟩
  have fixg : Preserved (table p) g :=
    (reflects (cellX _ (inc ht).1) g).mp ((eq t ht).symm ▸ cellX _ (inc ht).2)
  have kg := supported hm (show g ∈ stabilizer m (table p) from ⟨hg,fixg⟩)
  have test := same D (copies 1 (Subgroup.one_mem _)) _ (copies g kg)
  rw [orbit_faithful,orbit_faithful] at test
  obtain ⟨z,hz,ez⟩ := test.mp ⟨g,hg,rfl⟩
  have fixz := (reflects d.1 z).mp (ez.symm ▸ (copy_mem d kg).1)
  have kz := supported hn (show z ∈ stabilizer n (table p) from ⟨hz,fixz⟩)
  refine ⟨z,hz,fun u hu => Eq.trans ?_ (eq u hu)⟩
  rcases only _ (inc hu).1 with base|⟨a,ka,ha⟩
  · rw [base,(relabel_iff _ _).mpr fixz,(relabel_iff _ _).mpr fixg]
  rw [← ha,relabel_mul,relabel_mul,(ab a ka z kz).eq,(ab a ka g kg).eq,
    ← relabel_mul,← relabel_mul,ez]

theorem abelian_single_shape
    (ab : ∀ g ∈ candidates bond p, ∀ h ∈ candidates bond p, Commute g h)
    (d : D ∈ family bond (table p))
    (copies : ∀ g ∈ candidates bond p, relabel g D ∈ X)
    (only : ∀ F ∈ X, F = table p ∨ ∃ g ∈ candidates bond p, relabel g D = F)
    (hm : Marks bond m) (hn : Marks bond n)
    (same : concordant X (orbit m) (orbit n))
    {R : Set (Table I × Table I)} (inc : R ⊆ X ×ˢ X) :
    common m R ↔ common n R :=
  ⟨abelian_transfer ab d copies only hm hn same inc,
    abelian_transfer ab d copies only hn hm (fun _ u _ v => (same _ u _ v).symm) inc⟩

assert_kernel_only abelian_single_shape

namespace Grid

theorem one_agrees {E : Table Site} (e : E ∈ family Bond (table base))
    {R : Set (Table Site × Table Site)} (inc : R ⊆ oneShape E ×ˢ oneShape E) :
    common (ink false) R ↔ common (ink true) R := by
  have ab : ∀ g ∈ candidates Bond base, ∀ h ∈ candidates Bond base, Commute g h := by
    intro g kg h kh
    rcases (all_candidates g).mp kg with rfl|rfl|rfl|rfl <;>
      rcases (all_candidates h).mp kh with rfl|rfl|rfl|rfl <;>
      unfold Commute SemiconjBy <;> ext i <;> cases i <;> rfl
  refine abelian_single_shape ab e (fun g k => .inr ⟨g,k,rfl⟩)
    (fun _ h => h) (ink_marks false) (ink_marks true) (indistinguishable ?_) inc
  rintro _ (rfl|⟨g,k,rfl⟩)
  · exact center_mem Bond base_injective
  exact copy_mem e k

theorem two_disagree {ρ : ℝ} (pos : 0 < ρ) :
    ∃ E ∈ ball Bond base ρ, ∃ F ∈ ball Bond base ρ, E ≠ F ∧
      register E F A ⊆ ball Bond base ρ ×ˢ ball Bond base ρ ∧
      common (ink false) (register E F A) ∧ ¬ common (ink true) (register E F A) := by
  obtain ⟨E,e,F,f,ne,data⟩ := two_shapes pos
  obtain ⟨_,sub,t⟩ := data A ((all_candidates A).mpr (.inr (.inl rfl)))
  refine ⟨E,e,F,f,ne,sub,(t _ (ink_marks false)).mpr ((plain A).mpr (.inr (.inl rfl))),?_⟩
  intro h
  exact absurd (((t _ (ink_marks true)).mp h).1.2 Site.a Site.c) (by decide)

assert_kernel_only one_agrees
assert_kernel_only two_disagree

end Grid
end TetraStereo.Combinatorics.RingBoundary.Network
