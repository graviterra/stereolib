import TetraStereo.Combinatorics.UniversalRingReconstructionFlight
import TetraStereo.Combinatorics.UniversalRingReconstructionVelocity

/-!
# Ordered two-site probes in genuine Euclidean geometry

The test uses one common positive displacement parameter. Neither
knowledge of the hidden group nor a comparison of jointly marked
measurements is needed. Both checks on the chosen displacement use
only the original and perturbed distance tables.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology
noncomputable section
variable {I Y : Type} [DecidableEq I]

def probe (p : I → V) (t : ℝ) (i j : I) := table (fly p (velocity p i j) t)

theorem covariant (p : I → V) {g : Perm I} (h : Preserved (table p) g) (t : ℝ) (i j : I) :
    relabel g (probe p t (g i) (g j)) = probe p t i j := by
  have sq : ∀ i j, ‖p i - p j‖^2 = ‖(p ∘ g) i - (p ∘ g) j‖^2 := fun i j => (h i j).symm
  obtain ⟨L,b,e⟩ := UniversalStereo.Path.affine_of_sq sq
  have E (a : I) : p (g a) = L (p a) + b := (e a).symm
  have move (a : I) :
      fly p (velocity p (g i) (g j)) t (g a) = L (fly p (velocity p i j) t a) + b := by
    simp only [fly,velocity,weight,g.injective.eq_iff,E,add_sub_add_right_eq_sub,
      map_add,map_smul,map_sub]
    abel
  funext ⟨a,c⟩
  simp only [probe,relabel,table,move,add_sub_add_right_eq_sub,← map_sub,L.norm_map]

def Calibrated (p : I → V) (t : ℝ) :=
  (∀ i j, probe p t i j ∈ cell (table p)) ∧
  (∀ i j k l, i ≠ j → k ≠ l → probe p t i j = probe p t k l → i = k ∧ j = l)

variable [Fintype I] {p : I → V}

theorem calibrate (hn : 3 ≤ Fintype.card I) (inj : Function.Injective p)
    {U : Set (I → V)} (u : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Calibrated p t ∧ ∀ i j, fly p (velocity p i j) t ∈ U := by
  have stay : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, probe p t i j ∈ cell (table p) ∧
      fly p (velocity p i j) t ∈ U := by
    simp only [eventually_all]
    intro i j
    have ct := (fly_cont p (velocity p i j)).continuousAt (x := 0)
    have nh : table ⁻¹' cell (table p) ∩ U ∈ 𝓝 (fly p (velocity p i j) 0) := by
      rw [fly_zero]
      exact inter_mem (continuous_table.continuousAt ((cell_open _).mem_nhds (center _))) u
    exact nhdsWithin_le_nhds (ct nh)
  have split : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l : I, i ≠ j → k ≠ l →
      probe p t i j = probe p t k l → i = k ∧ j = l := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro k
    rw [eventually_all]
    intro l
    by_cases e : i ≠ j ∧ k ≠ l ∧ ¬ (i = k ∧ j = l)
    · have ne : table (velocity p i j) ≠ table (velocity p k l) :=
        fun eq => e.2.2 (velocity_unique hn inj e.1 e.2.1 eq)
      exact (separate_flights p ne).mono fun _ d _ _ eq => (d eq).elim
    exact Eventually.of_forall fun _ ij kl _ => by_contra fun bad => e ⟨ij,kl,bad⟩
  filter_upwards [stay,split] with t ht st
  exact ⟨⟨fun i j => (ht i j).1,st⟩,fun i j => (ht i j).2⟩

variable {read : Table I → Y} {m : Marking I} {t : ℝ}

omit [Fintype I] in
theorem pair_orbit (h : Faithful m read) (ok : Calibrated p t) {i j k l : I}
    (ij : i ≠ j) (kl : k ≠ l) :
    read (probe p t i j) = read (probe p t k l) ↔
      ∃ g ∈ stabilizer m (table p), g k = i ∧ g l = j := by
  constructor
  · intro eq
    obtain ⟨g,a,mv⟩ := (h _ _).mp eq
    have fix := (reflects (ok.1 i j) g).mp (mv.symm ▸ ok.1 k l)
    have same : probe p t (g k) (g l) = probe p t i j := by
      have e := (covariant p fix t k l).trans mv.symm
      have r := congrArg (relabel g⁻¹) e
      rw [relabel_mul,relabel_mul,mul_inv_cancel] at r
      exact r
    exact ⟨g,⟨a,fix⟩,ok.2 _ _ _ _ (g.injective.ne kl) ij same⟩
  rintro ⟨g,a,rfl,rfl⟩
  exact (h _ _).mpr ⟨g,a.1,covariant p a.2 t k l⟩

assert_kernel_only covariant
assert_kernel_only calibrate
assert_kernel_only pair_orbit

end
end TetraStereo.Combinatorics.RingBoundary.Recover
