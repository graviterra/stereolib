import TetraStereo.Combinatorics.UniversalRingBoundaryRange

/-!
# Local degree after arbitrary constraints

A fixed linkage can force symmetries. The local maximum number of
distinct labelled representatives is the symmetry order at the limit
divided by the least order recurring arbitrarily close to that limit.
The formulation with IsGreatest gives actual attainment in every
sufficiently small neighborhood, including at isolated points.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Set Topology
noncomputable section
open scoped Classical

theorem minimum_near {X : Type*} [TopologicalSpace X] (f : X → ℕ) (x : X) :
    ∃ a : ℕ, (∀ᶠ y in 𝓝 x, a ≤ f y) ∧ ∃ᶠ y in 𝓝 x, f y = a := by
  let A := (Finset.range (f x+1)).filter (fun k => ∀ᶠ y in 𝓝 x, k ≤ f y)
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _),Eventually.of_forall fun _ => Nat.zero_le _⟩⟩
  let a := A.max' ha
  have small := (Finset.mem_filter.mp (A.max'_mem ha)).2
  refine ⟨a,small,?_⟩
  by_contra never
  rw [not_frequently] at never
  have bigger : ∀ᶠ y in 𝓝 x, a+1 ≤ f y :=
    (small.and never).mono fun _ e => Nat.succ_le_of_lt (lt_of_le_of_ne e.1 (Ne.symm e.2))
  have mem : a+1 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le bigger.self_of_nhds),bigger⟩
  exact (Nat.not_succ_le_self a) (Finset.le_max' A _ mem)

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I)
    (S : Set (Table I)) {read : Table I → Y}

def LocalDegree (read : Table I → Y) (S : Set (Table I)) (D : S) (k : ℕ) :=
  ∃ W ∈ 𝓝 D.val, ∀ B ∈ 𝓝 D.val, B ⊆ W → IsGreatest (localSizes read (B ∩ S)) k

omit [Fintype I] [DecidableEq I] in
theorem localDegree_unique (D : S) {a b : ℕ}
    (ha : LocalDegree read S D a) (hb : LocalDegree read S D b) : a = b := by
  obtain ⟨U,u,a'⟩ := ha
  obtain ⟨V,v,b'⟩ := hb
  exact (a' (U ∩ V) (inter_mem u v) inter_subset_left).unique
    (b' (U ∩ V) (inter_mem u v) inter_subset_right)

theorem constrained_degree (h : Faithful m read) (stable : Stable m S) (D : S) :
    ∃ a k : ℕ, 0 < a ∧ (∀ᶠ E in 𝓝 D, a ≤ (fixes m S E).card) ∧
      (∃ᶠ E in 𝓝 D, (fixes m S E).card = a) ∧
      k * a = (fixes m S D).card ∧ LocalDegree read S D k ∧
      (Emerges m S D ↔ 1 < k) := by
  obtain ⟨a,low,often⟩ := minimum_near (fun E => (fixes m S E).card) D
  obtain ⟨E0,atMin,e0⟩ := (often.and_eventually (locally_multiplicity m S D)).exists
  let k := (copies m S D E0).card
  have ratio : k * a = (fixes m S D).card := by rw [← atMin]; exact e0
  have pos : 0 < a := by
    rw [← atMin]
    exact Finset.card_pos.mpr ⟨_,(mem_fixes m S E0 _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩⟩
  have upper : ∀ᶠ E in 𝓝 D, (copies m S D E).card ≤ k := by
    filter_upwards [low,locally_multiplicity m S D] with E le eq
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [ratio]
    exact (Nat.mul_le_mul_left _ le).trans_eq eq
  have oftenK : ∃ᶠ E in 𝓝 D, (copies m S D E).card = k := by
    apply (often.and_eventually (locally_multiplicity m S D)).mono
    intro E e
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [ratio,← e.1]
    exact e.2
  refine ⟨a,k,pos,low,often,ratio,?_,?_⟩
  · rw [Filter.Eventually,nhds_subtype_eq_comap] at upper
    obtain ⟨W,w,sub⟩ := Filter.mem_comap.mp upper
    obtain ⟨U,u,sep⟩ := isolate D.val
    obtain ⟨V,v,localEq⟩ := local_fiber m S h D
    refine ⟨W ∩ U ∩ V,inter_mem (inter_mem w u) v,fun B b small => ?_⟩
    constructor
    · have close : ∀ᶠ E : S in 𝓝 D, E.val ∈ B := continuous_subtype_val.continuousAt b
      obtain ⟨E,eq,eb,f⟩ := (oftenK.and_eventually (close.and
        (localEq B b (small.trans inter_subset_right)))).exists
      refine ⟨E.val,⟨eb,E.property⟩,?_⟩
      have identical : B ∩ S ∩ {F | read E.val = read F} = (copies m S D E : Set (Table I)) := by
        rw [f]
        refine Set.Subset.antisymm (fun _ p => ⟨p.1.1,p.2⟩) ?_
        rintro F ⟨fb,ef⟩
        obtain ⟨g,a,rfl⟩ := (h _ _).mp ef
        exact ⟨⟨fb,stable g a _ E.property⟩,ef⟩
      change (B ∩ S ∩ {F | read E.val = read F}).ncard = k
      rw [identical,Set.ncard_coe_finset,eq]
    rintro _ ⟨E,⟨eb,es⟩,rfl⟩
    let E' : S := ⟨E,es⟩
    have cover : B ∩ S ∩ {F | read E = read F} ⊆ (copies m S D E' : Set (Table I)) := by
      rintro F ⟨f,eq⟩
      obtain ⟨g,ag,rfl⟩ := (h _ _).mp eq
      exact Finset.mem_image.mpr ⟨g,(mem_fixes m S D g).mpr
        ⟨ag,sep E (small eb).1.2 g (small f.1).1.2⟩,rfl⟩
    apply (Set.ncard_le_ncard cover (copies m S D E').finite_toSet).trans
    rw [Set.ncard_coe_finset]
    exact sub (a := E') (small eb).1.1
  rw [emerges_iff_copies]
  constructor
  · intro freq
    obtain ⟨E,lt,le⟩ := (freq.and_eventually upper).exists
    exact lt_of_lt_of_le lt le
  exact fun lt => oftenK.mono fun _ eq => lt.trans_eq eq.symm

assert_kernel_only minimum_near
assert_kernel_only localDegree_unique
assert_kernel_only constrained_degree

end
end TetraStereo.Combinatorics.RingBoundary
