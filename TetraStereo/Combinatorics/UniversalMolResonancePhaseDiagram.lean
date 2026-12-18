import TetraStereo.Combinatorics.UniversalMolResonancePhaseChange

/-!
# The ground-state phase diagram of the six-spin Hamiltonian

No sign constraints or assumptions about degeneracy or the order of
crossings. Compare each joint state with every full-space eigenvector.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def EigenAt (x y z B F : ℝ) : Prop :=
  ∃ v : Config → ℝ, v ≠ 0 ∧ actionR x y z B v = F • v

def Joint (x y z B : ℝ) (t : Fin 4) (m F : ℝ) : Prop :=
  ∃ v : Config → ℝ, v ≠ 0 ∧ actionR x y z B v = F • v ∧
    spinSq v = quantum t • v ∧ longitudinal v = m • v

def PhysicalGround (x y z B : ℝ) (t : Fin 4) (m F : ℝ) : Prop :=
  Joint x y z B t m F ∧ ∀ G, EigenAt x y z B G → F ≤ G

def GroundSpin (x y z B : ℝ) (t : Fin 4) : Prop :=
  ∃ m F, PhysicalGround x y z B t m F

private theorem scaled (c d : Idx → ℝ) (F : ℝ) :
    synth vec d = F • synth vec c ↔ ∀ i, d i = F * c i := by
  have e : F • synth vec c = synth vec (fun i => F * c i) := by
    funext s
    simp only [Pi.smul_apply,smul_eq_mul,synth,Finset.mul_sum,mul_assoc]
  rw [e,basis.injective.eq_iff,funext_iff]

private theorem live (c : Idx → ℝ) : synth vec c ≠ 0 ↔ ∃ i, c i ≠ 0 := by
  have h : synth vec 0 = 0 := by funext s; simp [synth]
  rw [← h,ne_eq,basis.injective.eq_iff,funext_iff,not_forall]
  rfl

private theorem pick {A : BlockMatrices} {B F : ℝ} {c : Idx → ℝ}
    (h : ∀ i, inBlocks A B c i = F * c i) (i : Idx) (hi : c i ≠ 0) :
    Mode (A i.1.1) (F + B * mag i.1) := by
  refine ⟨fun j => c ⟨i.1,j⟩, fun z => hi (congrFun z i.2), ?_⟩
  intro j
  rw [add_mul]
  exact sub_eq_iff_eq_add.mp (h ⟨i.1,j⟩)

private theorem quantum_inj : Function.Injective quantum := by
  intro i j h
  unfold quantum at h
  have he : (i.val : ℝ) = j.val := by
    rcases lt_trichotomy (i.val : ℝ) (j.val : ℝ) with lt | eq | gt
    · exfalso; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
    · exact eq
    · exfalso; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  exact Fin.ext (Nat.cast_injective (R := ℝ) he)

/-- Every eigenvalue appears even when its eigenvector mixes sectors. -/
theorem decompose (x y z B F : ℝ) (e : EigenAt x y z B F) :
    ∃ t m E, level (matrices x y z) t m E ∧ F = E - B*m := by
  obtain ⟨v,nz,eq⟩ := e
  obtain ⟨c,rfl⟩ := basis.surjective v
  rw [action_change,scaled] at eq
  obtain ⟨i,hi⟩ := (live c).mp nz
  exact ⟨_,_,_,⟨i.1,rfl,rfl,pick eq i hi⟩,(add_sub_cancel_right _ _).symm⟩

/-- Lift a mode of any small block to a full joint eigenstate. -/
theorem realize (x y z B : ℝ) (t : Fin 4) (m E : ℝ)
    (h : level (matrices x y z) t m E) : Joint x y z B t m (E - B*m) := by
  classical
  obtain ⟨p,rfl,rfl,v,nz,ev⟩ := h
  let c : Idx → ℝ := fun i => if h : i.1 = p then v (h ▸ i.2) else 0
  have atp (j : Fin (dim p.1)) : c ⟨p,j⟩ = v j := by simp [c]
  have away (q : Copy) (ne : q ≠ p) (j : Fin (dim q.1)) : c ⟨q,j⟩ = 0 := by
    simp [c,ne]
  refine ⟨synth vec c,(live c).mpr ?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    exact ⟨⟨p,j⟩,by rw [atp]; exact hj⟩
  · rw [action_change,scaled]
    rintro ⟨q,j⟩
    by_cases he : q = p
    · subst q
      simp only [inBlocks,atp,ev,sub_mul]
    simp only [inBlocks,away q he,mul_zero,Finset.sum_const_zero,sub_zero]
  · rw [spin_change,scaled]
    rintro ⟨q,j⟩
    by_cases he : q = p
    · subst q; rfl
    rw [away q he,mul_zero,mul_zero]
  · rw [mz_change,scaled]
    rintro ⟨q,j⟩
    by_cases he : q = p
    · subst q; rfl
    rw [away q he,mul_zero,mul_zero]

theorem joint_iff (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    Joint x y z B t m F ↔ level (matrices x y z) t m (F + B*m) := by
  constructor
  · rintro ⟨v,nz,eq,sq,mz⟩
    obtain ⟨c,rfl⟩ := basis.surjective v
    rw [action_change,scaled] at eq
    rw [spin_change,scaled] at sq
    rw [mz_change,scaled] at mz
    obtain ⟨i,hi⟩ := (live c).mp nz
    have hm := mul_right_cancel₀ hi (mz i)
    refine ⟨i.1,quantum_inj (mul_right_cancel₀ hi (sq i)),hm,?_⟩
    rw [← hm]
    exact pick eq i hi
  · intro h
    simpa only [add_sub_cancel_right] using realize x y z B t m _ h

theorem physical_iff (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    PhysicalGround x y z B t m F ↔ Ground (level (matrices x y z)) B t m (F + B*m) := by
  unfold PhysicalGround Ground
  rw [joint_iff,add_sub_cancel_right]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h a b e l
    obtain ⟨v,nz,eq,_⟩ := realize x y z B a b e l
    exact h _ ⟨v,nz,eq⟩
  · intro h G g
    obtain ⟨a,b,e,l,rfl⟩ := decompose x y z B G g
    exact h a b e l

/-- Joint ground states with ties retained, including all M at B = 0. -/
theorem ground_levels (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    PhysicalGround x y z B t m F ↔ level (matrices x y z) t m (F+B*m) ∧
      Wins (low x y z) B t ∧ F+B*m = low x y z t ∧ B*m = |B| * (t.val : ℝ) := by
  rw [physical_iff,ground_iff (sector_bounds _)]
  rfl

/-- The four intercepts are least real roots of explicit determinants
of order at most four. Every ground sector is retained at a tie. -/
theorem diagram (x y z B : ℝ) (t : Fin 4) :
    GroundSpin x y z B t ↔ Wins (low x y z) B t := by
  unfold low
  rw [← sector_iff (sector_bounds _)]
  constructor
  · rintro ⟨m,F,h⟩
    exact ⟨m,_,(physical_iff x y z B t m F).mp h⟩
  · rintro ⟨m,E,h⟩
    refine ⟨m,E-B*m,(physical_iff x y z B t m _).mpr ?_⟩
    rwa [sub_add_cancel]

theorem exists_spin (x y z B : ℝ) : ∃ t, GroundSpin x y z B t := by
  obtain ⟨t,h⟩ := exists_winner (low x y z) B
  exact ⟨t,(diagram x y z B t).mpr h⟩

assert_kernel_only decompose
assert_kernel_only realize
assert_kernel_only joint_iff
assert_kernel_only physical_iff
assert_kernel_only ground_levels
assert_kernel_only diagram
assert_kernel_only exists_spin
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
