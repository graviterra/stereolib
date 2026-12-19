import TetraStereo.Combinatorics.UniversalRingNetworkSensorSurvival
import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbit

/-!
# Any locally constant observation survives a terminal atom swing

All edge lengths are exact. Additional admissibility conditions may be
imposed when they hold in a whole relative neighbourhood of the initial
placement. The witness moves just the terminal site. The open patch about
the witness allows all admissible sites to move.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {p : I → V} {i j : I}
  {A W : (I → V) → Prop}

def Moved (p : I → V) (i : I) (q : I → V) :=
  q i ≠ p i ∧ ∀ k, k ≠ i → q k = p k

private theorem swing (h : Leaf bond i j) (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, Locked bond p q ∧ Moved p i q := by
  classical
  let f := Function.update p i
  have ct : Continuous f := continuous_const.update i continuous_id
  have lim : Tendsto f (𝓝 (p i)) (𝓝 p) := by
    simpa [f] using ct.tendsto (p i)
  apply lim.frequently
  have a : Off (p i - p j) (p j - p j) :=
    ⟨p i - p j,by simp,(real_inner_self_pos.mpr (sub_ne_zero.mpr (hp.ne h.1))).ne'⟩
  apply (turn a a).mono
  rintro y ⟨r,_,tilt⟩
  have stay (k : I) (ne : k ≠ i) : f y k = p k := Function.update_of_ne ne _ _
  have radius : table (f y) (i,j) = table p (i,j) := by
    simpa [f,table,h.1.symm] using r
  refine ⟨?_,?_,stay⟩
  · intro x z e
    by_cases b : x = i
    · subst x
      rw [h.2 z (.inl e)]
      exact radius
    by_cases d : z = i
    · subst z
      rw [h.2 x (.inr e)]
      simpa only [table,norm_sub_rev (f y j) (f y i),norm_sub_rev (p j) (p i)] using radius
    simp only [table,stay _ b,stay _ d]
  intro same
  have eq : y = p i := by simpa [f] using same
  exact tilt (by simp [eq])

variable [Fintype I]

/-- The site genuinely changes even if the starting geometry already
has trivial permutation symmetry. -/
theorem strict_loss (h : Leaf bond i j) (n : 4 ≤ Fintype.card I) (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧ free (table q) := by
  rw [frequently_iff]
  intro U hu
  obtain ⟨W,inside,op,inW⟩ := mem_nhds_iff.mp hu
  obtain ⟨q,⟨l,d,stay⟩,inj,qw⟩ := ((swing h hp).and_eventually
    ((keep_injective hp).and (show ∀ᶠ q in 𝓝 p, q ∈ W from op.mem_nhds inW))).exists
  have away : ∀ᶠ z in 𝓝 q, z i ≠ p i :=
    (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl.mem_nhds d
  obtain ⟨z,⟨fixed,lock,inj',_,good⟩,ne,zW⟩ := ((h.separate_one n inj).and_eventually
    (away.and (show ∀ᶠ z in 𝓝 q, z ∈ W from op.mem_nhds qw))).exists
  exact ⟨z,inside zW,⟨ne,fun k e => (fixed k e).trans (stay k e)⟩,
    fun x y b => (lock x y b).trans (l x y b),inj',good⟩

omit [Fintype I] in
theorem free_iff {q : I → V} :
    free (table q) ↔ loses {g | g ≠ 1} q := by
  exact ⟨fun u g ne v => ne (u g v),
    fun h g v => Classical.byContradiction fun ne => h g ne v⟩

/-- Arbitrarily close to p, one terminal site suffices to enter a relatively open
region where no nonidentity site permutation preserves the complete metric. -/
theorem open_loss (h : Leaf bond i j) (n : 4 ≤ Fintype.card I) (hp : Function.Injective p)
    (extra : ∀ᶠ q in 𝓝 p, Locked bond p q → Function.Injective q → A q)
    (stable : patch (legal bond p A) W p) :
    ∃ᶠ q in 𝓝 p, Moved p i q ∧ legal bond p A q ∧
      patch (legal bond p A) (fun z => W z ∧ free (table z)) q := by
  let D := fun q => Moved p i q ∧ A q
  have local' : patch (legal bond p D) (patch (legal bond p A) W) p :=
    stable.eventually_nhds.mono fun _ a _ => a
  have dense : ∃ᶠ q in 𝓝 p, legal bond p D q ∧ loses {g | g ≠ 1} q := by
    apply ((strict_loss h n hp).and_eventually extra).mono
    rintro q ⟨⟨m,l,k,u⟩,v⟩
    exact ⟨⟨l,k,m,v l k⟩,free_iff.mp u⟩
  apply ((stable_survival local').mpr dense).mono
  rintro q ⟨a,u⟩
  have t := u.self_of_nhds a
  exact ⟨a.2.2.1,⟨a.1,a.2.1,a.2.2.2⟩,(t.1.and (loss_open t.2)).mono
    fun _ w valid => ⟨w.1 valid,free_iff.mpr w.2⟩⟩

theorem constant_reading (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) (read : (I → V) → Y)
    (stable : ∀ᶠ q in 𝓝 p, Locked bond p q → Function.Injective q → read q = read p) :
    ∃ᶠ q in 𝓝 p, Moved p i q ∧ Locked bond p q ∧ Function.Injective q ∧
      ∀ᶠ z in 𝓝 q, Locked bond p z → read z = read p ∧ free (table z) := by
  have keep : patch (legal bond p (fun _ => True)) (fun z => read z = read p) p :=
    stable.mono fun _ a u => a u.1 u.2.1
  apply (open_loss h n hp (Eventually.of_forall fun _ _ _ => trivial) keep).mono
  rintro q ⟨m,l,w⟩
  exact ⟨m,l.1,l.2.1,(w.and (keep_injective l.2.1)).mono
    fun _ u valid => u.1 ⟨valid,u.2,trivial⟩⟩

assert_kernel_only strict_loss
assert_kernel_only free_iff
assert_kernel_only open_loss
assert_kernel_only constant_reading
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorLeaf
