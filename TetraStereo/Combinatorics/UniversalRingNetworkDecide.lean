import TetraStereo.Combinatorics.UniversalRingNetworkCompute

/-! # The original reading model, from exact inference to a decision -/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

variable {X : Set (Table I)} {C : Finset (Finset (Perm I))}

def OrdinaryIdentifies (bond : I → I → Prop) (p : I → V) (X : Set (Table I)) :=
  ∀ m m', Marks bond m → Marks bond m' → concordant X (orbit m) (orbit m') →
    stabilizer m (table p) = stabilizer m' (table p)

theorem ordinary_implies_joint [Fintype I] (w : Window bond p X)
    (id : OrdinaryIdentifies bond p X) : JointIdentifies bond p X := by
  rw [joint_criterion w,separates_iff,eq_bot_iff]
  intro g hg
  change g = 1
  by_contra ne
  obtain ⟨u,v,hu,hv,diff,same⟩ := hidden_pair (fun _ e => (w.real e).1) hg ne
  apply diff
  apply id u v hu hv
  intro A e B f
  rw [orbit_faithful u,orbit_faithful v]
  simpa only [common,Set.mem_singleton_iff,forall_eq] using
    same {(A,B)} (singleton_subset_iff.mpr (show (A,B) ∈ X ×ˢ X from ⟨e,f⟩))

variable [DecidableEq I] [Fintype I] (sites : List I) (bond : I → I → Prop)
  [DecidableRel bond] (d : I × I → ℚ)
  (full : ∀ i, i ∈ sites) (hd : (fun ij => (d ij : ℝ)) = table p)

include full hd

theorem actual_group (hm : Marks bond m) :
    ∃ H ∈ groups sites bond d, (↑H : Set (Perm I)) = stabilizer m (table p) := by
  let s := ((stabilizer m (table p) : Set (Perm I))).toFinite
  exact ⟨s.toFinset,(groups_iff sites bond d full hd _).mpr ⟨m,hm,s.coe_toFinset⟩,s.coe_toFinset⟩

theorem ordinaryCheck_iff (w : Window bond p X) (spec : Represents C X) :
    ordinaryCheck sites bond d C = true ↔ OrdinaryIdentifies bond p X := by
  have key {H G : Finset (Perm I)} {u v : Marking I} (hu : Marks bond u) (hv : Marks bond v)
      (h : (↑H : Set (Perm I)) = stabilizer u (table p))
      (g : (↑G : Set (Perm I)) = stabilizer v (table p)) :
      (∀ S ∈ C, ∀ a ∈ ambient sites bond d, accepts H S a = accepts G S a) ↔
        concordant X (orbit u) (orbit v) := by
    rw [ordinary_iff w hu hv (orbit_faithful u) (orbit_faithful v)]
    constructor
    · intro eq S s a ha
      obtain ⟨T,t,rfl⟩ := spec.lift s
      rw [← accepts_iff h,← accepts_iff g,eq T t a ((ambient_iff sites bond d full hd a).mpr ha)]
    intro same S s a ha
    rw [Bool.eq_iff_iff,accepts_iff h,accepts_iff g]
    exact same _ ((spec S).mp s) a ((ambient_iff sites bond d full hd a).mp ha)
  rw [ordinary_spec]
  constructor
  · intro h u v hu hv data
    obtain ⟨H,hH,eq⟩ := actual_group sites bond d full hd hu
    obtain ⟨G,hG,eq'⟩ := actual_group sites bond d full hd hv
    have e := h H hH G hG ((key hu hv eq eq').mpr data)
    exact SetLike.coe_injective (eq.symm.trans (e.symm ▸ eq'))
  intro h H hH G hG data
  obtain ⟨u,hu,eq⟩ := (groups_iff sites bond d full hd H).mp hH
  obtain ⟨v,hv,eq'⟩ := (groups_iff sites bond d full hd G).mp hG
  apply Finset.coe_injective
  rw [eq,eq',h u v hu hv ((key hu hv eq eq').mp data)]

/-- Sound and complete even when the true group is not identifiable.
Every returned group has a compatible marking on the entire window. -/
theorem decode_iff (w : Window bond p X) (spec : Represents C X)
    (hm : Marks bond m) (faith : Faithful m read)
    (data : Finset (Perm I) → Perm I → Bool)
    (obs : ∀ S ∈ C, ∃ A ∈ X, mask A = ↑S ∧ ∀ a ∈ candidates bond p,
      data S a = true ↔ read A = read (relabel a A)) (H : Finset (Perm I)) :
    H ∈ decode sites bond d C data ↔
      ∃ u, Marks bond u ∧ (↑H : Set (Perm I)) = stabilizer u (table p) ∧
        concordant X read (orbit u) := by
  have answer (S) (s : S ∈ C) (a) (ha : a ∈ candidates bond p) :
      data S a = true ↔ hit (stabilizer m (table p)) ↑S a := by
    obtain ⟨A,e,x,eq⟩ := obs S s
    rw [eq a ha,← x]
    exact response faith (w.real e).1 ha.2
  rw [decode_spec,groups_iff sites bond d full hd]
  constructor
  · rintro ⟨⟨u,hu,eq⟩,good⟩
    refine ⟨u,hu,eq,(ordinary_iff w hm hu faith (orbit_faithful u)).mpr ?_⟩
    intro S s a ha
    obtain ⟨T,t,rfl⟩ := spec.lift s
    rw [← answer T t a ha,← accepts_iff eq,good T t a ((ambient_iff sites bond d full hd a).mpr ha)]
  rintro ⟨u,hu,eq,rel⟩
  refine ⟨⟨u,hu,eq⟩,fun S s a ha => ?_⟩
  have k := (ambient_iff sites bond d full hd a).mp ha
  rw [Bool.eq_iff_iff,answer S s a k,accepts_iff eq]
  exact (ordinary_iff w hm hu faith (orbit_faithful u)).mp rel _ ((spec S).mp s) a k

assert_kernel_only ordinary_implies_joint
assert_kernel_only actual_group
assert_kernel_only ordinaryCheck_iff
assert_kernel_only decode_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network
