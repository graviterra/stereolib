import TetraStereo.Combinatorics.UniversalRingNetworkSensorLeaf
import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbitBudget

/-!
# One terminal site and uniformly stable threshold measurements

The finite sensor family may include continuous functions of the
entire placement. Every bit stays the same under independent readout
errors in a common box throughout a relatively open set of shapes.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor
noncomputable section
open SensorOrbit

variable {I J : Type} {bond : I → I → Prop} {p : I → V} {i j : I}
  {T : Set ℝ} {D : (I → V) → J → ℝ} {r : ℝ}

def intact (D : (I → V) → J → ℝ) (T : Set ℝ) (r : ℝ) (p q : I → V) :=
  ∀ F, Within (D q) F r → ∀ t ∈ T, ∀ k, F k < t ↔ D p k < t

variable [Finite J]

theorem buffer (finite : T.Finite) (cont : ∀ k, ContinuousAt (fun q => D q k) p)
    (gap : ∀ t ∈ T, ∀ k, r < |D p k - t|) :
    ∀ᶠ q in 𝓝 p, intact D T r p q := by
  have local' : ∀ᶠ q in 𝓝 p, ∀ t ∈ T, ∀ k, ∀ x : ℝ,
      |x - D q k| ≤ r → (x < t ↔ D p k < t) := by
    refine (eventually_all_finite finite).mpr fun t ht => eventually_all.mpr fun k => ?_
    have h := gap t ht k
    rcases lt_or_ge (D p k) t with l|l
    · rw [abs_of_neg (sub_neg.mpr l)] at h
      have a : D p k < t - r := by linarith
      filter_upwards [(cont k).eventually (gt_mem_nhds a)] with q b x v
      change D q k < t - r at b
      exact iff_of_true (by linarith only [(abs_le.mp v).2,b]) l
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
    have a : t + r < D p k := by linarith
    filter_upwards [(cont k).eventually (lt_mem_nhds a)] with q b x v
    change t + r < D q k at b
    exact iff_of_false (by linarith only [(abs_le.mp v).1,b]) l.not_gt
  exact local'.mono fun _ h _ ok t ht k => h t ht k _ (ok k)

theorem positive_gap (finite : T.Finite) (off : ∀ t ∈ T, ∀ k, D p k ≠ t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ T, ∀ k, r < |D p k - t| := by
  have small : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ T, ∀ k, r < |D p k - t| := by
    refine (eventually_all_finite finite).mpr fun t ht => eventually_all.mpr fun k => ?_
    exact gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (off t ht k)))
  have gt : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (gt.and (small.filter_mono nhdsWithin_le_nhds)).exists

variable [Fintype I]

theorem strict_bank (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) (finite : T.Finite)
    (cont : ∀ k, ContinuousAt (fun q => D q k) p)
    (gap : ∀ t ∈ T, ∀ k, r < |D p k - t|) :
    ∃ᶠ q in 𝓝 p, Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧
      ∀ᶠ z in 𝓝 q, Locked bond p z → intact D T r p z ∧ free (table z) := by
  have keep : patch (legal bond p (fun _ => True)) (intact D T r p) p :=
    (buffer finite cont gap).mono fun _ h _ => h
  apply (open_loss h n hp (Eventually.of_forall fun _ _ _ => trivial) keep).mono
  rintro q ⟨m,l,w⟩
  exact ⟨m,l.1,l.2.1,(w.and (keep_injective l.2.1)).mono
    fun _ u valid => u.1 ⟨valid,u.2,trivial⟩⟩

theorem bank (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) (finite : T.Finite)
    (cont : ∀ k, ContinuousAt (fun q => D q k) p)
    (off : ∀ t ∈ T, ∀ k, D p k ≠ t) :
    ∃ r : ℝ, 0 < r ∧ ∃ᶠ q in 𝓝 p,
      Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧
      ∀ᶠ z in 𝓝 q, Locked bond p z → intact D T r p z ∧ free (table z) := by
  obtain ⟨r,pos,gap⟩ := positive_gap finite off
  exact ⟨r,pos,strict_bank h n hp finite cont gap⟩

/-- With all pair distances sampled, even the *entire* observation
stabilizer inside any candidate set stays exactly unchanged. -/
theorem distance_bank (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) (finite : T.Finite)
    (off : ∀ t ∈ T, ∀ a b, ‖p a - p b‖ ≠ t) :
    let d : (I → V) → Table I := fun q k => ‖q k.1 - q k.2‖
    ∃ r : ℝ, 0 < r ∧ ∃ᶠ q in 𝓝 p,
      Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧
      ∀ᶠ z in 𝓝 q, Locked bond p z → free (table z) ∧
        ∀ F, Within (d z) F r → ∀ G, SensorOrbit.observed G F T =
          SensorOrbit.observed G (d p) T := by
  intro d
  obtain ⟨r,pos,w⟩ := bank h n hp finite (D := d)
    (fun _ => by unfold d; fun_prop) (fun t ht k => off t ht k.1 k.2)
  refine ⟨r,pos,w.mono ?_⟩
  rintro q ⟨m,l,u,stay⟩
  refine ⟨m,l,u,stay.mono ?_⟩
  intro z a locked
  obtain ⟨yes,no⟩ := a locked
  refine ⟨no,fun F ok G => ?_⟩
  have eq (t) (ht : t ∈ T) : cut F t = cut (d p) t := by
    funext k
    simp only [cut,yes F ok t ht k]
  ext g
  exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht => by rw [eq t ht]

assert_kernel_only buffer
assert_kernel_only positive_gap
assert_kernel_only strict_bank
assert_kernel_only bank
assert_kernel_only distance_bank
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
