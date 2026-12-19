import TetraStereo.Combinatorics.UniversalRingNetworkSensorLeafBank

/-!
# The whole initial symmetry group as an observation of asymmetric shapes

Choose thresholds using only the ordered list of scalar readings at the
original placement, with no group input. A uniform positive error bound,
the same set of thresholds and every candidate set work throughout
relative open patches arbitrarily close to that placement.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor
noncomputable section
open SensorOrbit

/-- Put one cut in the gap below each reading with a strictly smaller
predecessor. Repeated readings require no extra cut. -/
theorem calibration {J : Type} [Fintype J] (D : J → ℝ) :
    ∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ Fintype.card J ∧
      (∀ t ∈ T, ∃ a b, D a < t ∧ t < D b) ∧
      (∀ t ∈ T, ∀ k, D k ≠ t) ∧
      ∀ x y, (∀ t ∈ T, D x < t ↔ D y < t) ↔ D x = D y := by
  classical
  let U := {y : J | ∃ x, D x < D y}
  have between (y : U) : ∃ t, t < D y.val ∧ ∀ x, D x < D y.val → D x < t := by
    obtain ⟨x,hx⟩ := y.property
    let s := Finset.univ.filter (fun k => D k < D y.val)
    have hx' : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    obtain ⟨z,hz,high⟩ := s.exists_max_image D ⟨x,hx'⟩
    obtain ⟨t,a,b⟩ := exists_between (Finset.mem_filter.mp hz).2
    exact ⟨t,b,fun j e => (high j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)).trans_lt a⟩
  choose cutAt facts using between
  let T := Set.range cutAt
  have sep (x y : J) (l : D x < D y) : ∃ t ∈ T, D x < t ∧ t < D y := by
    let u : U := ⟨y,x,l⟩
    exact ⟨_,⟨u,rfl⟩,(facts u).2 _ l,(facts u).1⟩
  refine ⟨T,Set.finite_range _,?_,?_,?_,?_⟩
  · dsimp only [T]
    rw [← Set.image_univ]
    apply (Set.ncard_image_le Set.finite_univ).trans
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · rintro _ ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := u.property
    exact ⟨x,u.val,(facts u).2 _ hx,(facts u).1⟩
  · rintro _ ⟨u,rfl⟩ x e
    exact ((facts u).2 x (e.trans_lt (facts u).1)).ne e
  intro x y
  constructor
  · intro both
    rcases lt_trichotomy (D x) (D y) with e|e|e
    · obtain ⟨t,h,a,b⟩ := sep _ _ e
      exact (b.asymm ((both _ h).mp a)).elim
    · exact e
    obtain ⟨t,h,a,b⟩ := sep _ _ e
    exact (b.asymm ((both _ h).mpr a)).elim
  intro e t _
  rw [e]

variable {I : Type} [Fintype I] {bond : I → I → Prop} {p : I → V} {i j : I}

def lengths (q : I → V) : Table I := fun k => ‖q k.1 - q k.2‖

theorem full_bank (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) :
    ∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ (Fintype.card I)^2 ∧ (∀ t ∈ T, 0 < t) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ᶠ q in 𝓝 p,
        Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧
        ∀ᶠ z in 𝓝 q, Locked bond p z → free (table z) ∧
          ∀ F, Within (lengths z) F r → ∀ G, SensorOrbit.observed G F T = G ∩ mask (table p) := by
  obtain ⟨T,finite,c,b,off,eq⟩ := calibration (lengths p)
  have base (G : Set (Perm I)) : SensorOrbit.observed G (lengths p) T = G ∩ mask (table p) := by
    ext g
    constructor
    · rintro ⟨k,m⟩
      refine ⟨k,fun x y => ?_⟩
      have d := (eq (x,y) (g x,g y)).mp (fun t a => cut_iff.mp (m t a) (x,y))
      exact congrArg (fun a : ℝ => a^2) d.symm
    rintro ⟨k,m⟩
    refine ⟨k,fun t a => cut_iff.mpr ?_⟩
    rintro ⟨x,y⟩
    exact (eq (x,y) (g x,g y)).mpr
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (m x y)).symm t a
  obtain ⟨r,pos,moves⟩ := distance_bank h n hp finite (fun t u a b => off t u (a,b))
  refine ⟨T,finite,by simpa [sq] using c,?_,r,pos,moves.mono ?_⟩
  · intro t u
    obtain ⟨a,_,l,_⟩ := b t u
    exact lt_of_le_of_lt (norm_nonneg _) l
  rintro q ⟨m,l,k,v⟩
  refine ⟨m,l,k,v.mono ?_⟩
  intro z w a
  exact ⟨(w a).1,fun F e G => ((w a).2 F e G).trans (base G)⟩

assert_kernel_only calibration
assert_kernel_only full_bank
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
