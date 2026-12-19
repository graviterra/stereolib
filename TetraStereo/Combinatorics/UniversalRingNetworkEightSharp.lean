import TetraStereo.Combinatorics.UniversalRingNetworkEightHidden
import TetraStereo.Combinatorics.UniversalRingNetworkEightMove

/-!
# Two different shapes are necessary and sufficient

A query consists of only two pairs. An affirmative answer requires one
permutation fitting both. A single shape fails even with all its copies,
the centre and unrestricted joint queries.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
noncomputable section
variable {E F : Table Site}

def oneShape (E : Table Site) :=
  insert (table base) ((fun g => relabel g E) '' (candidates Bond base : Set (Perm Site)))

private theorem commutes {g : Perm Site} (h : g ∈ candidates Bond base) :
    Commute A g ∧ Commute B g := by
  rcases (all_candidates g).mp h with rfl|rfl|rfl|rfl <;>
    constructor <;> unfold Commute SemiconjBy <;> ext i <;> cases i <;> rfl

theorem one_fails (e : E ∈ family Bond (table base)) :
    ¬ JointIdentifies Bond base (oneShape E) := by
  have sub : oneShape E ⊆ cell (table base) := by
    rintro _ (rfl|⟨g,h,rfl⟩)
    · exact center _
    exact (copy_mem e h).1
  obtain ⟨z,k,ne,fix,com⟩ : ∃ z ∈ candidates Bond base, z ≠ 1 ∧ z ∈ mask E ∧
      ∀ g ∈ candidates Bond base, Commute z g := by
    rcases unavoidable e with l|r
    · exact ⟨A,(all_candidates A).mpr (.inr (.inl rfl)),
        fun t => absurd (Equiv.congr_fun t a) (by decide),l,fun _ h => (commutes h).1⟩
    exact ⟨B,(all_candidates B).mpr (.inr (.inr (.inl rfl))),
      fun t => absurd (Equiv.congr_fun t c) (by decide),r,fun _ h => (commutes h).2⟩
  have n : z ∈ blind (candidates Bond base) (oneShape E) := by
    refine ⟨k,?_⟩
    rintro _ (rfl|⟨g,h,rfl⟩)
    · exact k.2
    change Preserved (relabel g E) z
    rw [← relabel_iff,relabel_mul,← (com g h).eq,← relabel_mul,(relabel_iff _ _).mpr fix]
  obtain ⟨m,m',hm,hm',diff,all⟩ := hidden_pair sub n ne
  exact fun id => diff (id m m' hm hm' fun R _ inc => all R inc)

def register (E F : Table Site) (g : Perm Site) : Set (Table Site × Table Site) :=
  {(E,relabel g E),(F,relabel g F)}

private theorem two_free (hu : E (u,a) ≠ E (u,b)) (hv : F (v,c) ≠ F (v,d))
    {g : Perm Site} (k : g ∈ candidates Bond base) (e : g ∈ mask E) (f : g ∈ mask F) :
    g = 1 := by
  rcases (all_candidates _).mp k with h|rfl|rfl|rfl
  · exact h
  · exact (hu (e u a).symm).elim
  · exact (hv (f v c).symm).elim
  exact (hu (e u a).symm).elim

theorem two_solve (e : E ∈ family Bond (table base))
    (hu : E (u,a) ≠ E (u,b)) (hv : F (v,c) ≠ F (v,d))
    (m : Marking Site) (hm : Marks Bond m) (g : Perm Site) (k : g ∈ candidates Bond base) :
    common m (register E F g) ↔ g ∈ stabilizer m (table base) := by
  constructor
  · rintro ⟨z,h,t⟩
    have ex : relabel z E = relabel g E := t _ (mem_insert _ _)
    have fx : relabel z F = relabel g F := t _ (mem_insert_of_mem _ (mem_singleton _))
    have ok : z ∈ stabilizer m (table base) :=
      ⟨h,(reflects e.1 z).mp (ex.symm ▸ (copy_mem e k).1)⟩
    have id := two_free hu hv
      ((candidates Bond base).mul_mem (supported hm ok) ((candidates Bond base).inv_mem k))
      (match_iff.mp ex) (match_iff.mp fx)
    rwa [← mul_inv_eq_one.mp id]
  intro h
  refine ⟨g,h.1,?_⟩
  rintro t (rfl|ht)
  · rfl
  rw [mem_singleton_iff] at ht
  rw [ht]

theorem two_shapes {ρ : ℝ} (pos : 0 < ρ) :
    ∃ E ∈ ball Bond base ρ, ∃ F ∈ ball Bond base ρ, E ≠ F ∧
    ∀ g ∈ candidates Bond base, (register E F g).Finite ∧
      register E F g ⊆ ball Bond base ρ ×ˢ ball Bond base ρ ∧
      ∀ m, Marks Bond m → (common m (register E F g) ↔ g ∈ stabilizer m (table base)) := by
  have stays : ∀ᶠ q in 𝓝 base, Locked Bond base q → table q ∈ ball Bond base ρ := by
    have n : ∀ᶠ q in 𝓝 base, table q ∈ cell (table base) ∩ Metric.ball (table base) ρ :=
      (continuous_table.tendsto _).eventually (inter_mem
        ((cell_open _).mem_nhds (center _)) (Metric.ball_mem_nhds _ pos))
    exact (n.and (keep_injective base_injective)).mono fun q h lock =>
      ⟨⟨h.1.1,⟨q,h.2,rfl⟩,lock⟩,h.1.2⟩
  obtain ⟨q,⟨l,hu⟩,eq⟩ := (move_u.and_eventually stays).exists
  obtain ⟨w,⟨l',hv⟩,ew⟩ := (move_v.and_eventually stays).exists
  have x := eq l
  have y := ew l'
  have win := local_window Bond base_injective pos
  refine ⟨_,x,_,y,?_,fun g k => ⟨(finite_singleton _).insert _,?_,fun m hm =>
    two_solve x.1 hu hv m hm g k⟩⟩
  · intro same
    rcases unavoidable x.1 with left|right
    · exact hu (left u a).symm
    rw [same] at right
    exact hv (right v c).symm
  rintro t (rfl|h)
  · exact ⟨x,win.copies g k _ x⟩
  rw [mem_singleton_iff] at h
  rw [h]
  exact ⟨y,win.copies g k _ y⟩

theorem sharp {ρ : ℝ} (pos : 0 < ρ) :
    ¬ OrdinaryIdentifies Bond base (ball Bond base ρ) ∧
    (∀ E ∈ ball Bond base ρ, ¬ JointIdentifies Bond base (oneShape E)) ∧
    JointIdentifies Bond base (ball Bond base ρ) := by
  refine ⟨ordinary_fails (fun _ e => e.1),fun _ e => one_fails e.1,?_⟩
  obtain ⟨E,_,F,_,_,data⟩ := two_shapes pos
  intro m m' h h' same
  ext g
  by_cases k : g ∈ candidates Bond base
  · obtain ⟨fin,sub,sol⟩ := data g k
    exact (sol m h).symm.trans ((same _ fin sub).trans (sol m' h'))
  exact iff_of_false (fun z => k (supported h z)) (fun z => k (supported h' z))

assert_kernel_only one_fails
assert_kernel_only two_solve
assert_kernel_only two_shapes
assert_kernel_only sharp

end

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
