import TetraStereo.Combinatorics.UniversalMolIdealThreeRule

/-!
# A lone E forces a persistent hand, even across changes of lengths
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ} {a b c x y z : V}
open private offset from TetraStereo.Combinatorics.UniversalMolIdealThreeSingle

/-- Keep the incoming and outgoing directions of the first turn and the
residual of the solitary E. All other degrees of freedom are existential. -/
def Marked (s d : ℝ) (k : ℕ) (a b x : V) : Prop :=
  ∃ c y z : V, Turn a b ∧ Turn b c ∧ Turn c a ∧
    DiskTest d a 1 x ∧ DiskTest d b k y ∧ DiskTest d c k z ∧
    advance s d 1 a + advance s d k b + advance s d k c + x + y + z = 0

theorem marked_iff (hd : 0 < d) :
    Closes s d (word 1 k k) ↔ ∃ a b x, Marked s d k a b x := by
  rw [word_iff hd]
  constructor
  · rintro ⟨a,b,c,x,y,z,h⟩
    exact ⟨a,b,x,c,y,z,h⟩
  rintro ⟨a,b,x,c,y,z,h⟩
  exact ⟨a,b,c,x,y,z,h⟩

theorem tilt (hd : 0 < d) (h : Marked s d k a b x) :
    |⟪b,x⟫_ℝ| ≤ 3*d/4 - ((k:ℝ)-1)*(s-d)/2 := by
  obtain ⟨c,y,z,ab,bc,ca,hx,hy,hz,w⟩ := h
  have f := (offset ab bc ca s d k x y z).mp w
  have g := congrArg (fun v => ⟪b,v⟫_ℝ) f
  have j' := congrArg (fun v => ⟪c,v⟫_ℝ) f
  have l := congrArg (fun v => ⟪v,x⟫_ℝ) (triangle ab bc ca)
  dsimp only at g j' l
  rw [inner_add_right,hy.1,inner_sub_right,real_inner_smul_right,ab.symm.2.2] at g
  rw [inner_add_right,hz.1,inner_sub_right,real_inner_smul_right,ca.2.2] at j'
  rw [inner_add_left,inner_add_left,hx.1,inner_zero_left] at l
  apply abs_le.mpr
  constructor <;> linarith only [g,j',l,(abs_le.mp (project hd bc hz)).1,
    (abs_le.mp (project hd bc.symm hy)).1]

theorem locked (hd : 0 < d) (hs : d < s) (hk : 2 ≤ k) (h : Marked s d k a b x) :
    det a b x ≠ 0 := by
  have bound := tilt hd h
  have p : 0 < ((k:ℝ)-1)*(s-d)/2 :=
    div_pos (mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < k by omega)))
      (sub_pos.mpr hs)) (by norm_num)
  have sq := pow_lt_pow_left₀ (show |⟪b,x⟫_ℝ| < 3*d/4 by linarith) (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at sq
  obtain ⟨c,y,z,ab,_,_,hx,_⟩ := h
  have m : 4*⟪x,x⟫_ℝ = 3*d^2 := by simpa using hx.2
  have g := HexagonCage.gram a b x
  rw [ab.1,ab.2.1,ab.2.2,hx.1] at g
  intro e
  rw [e] at g
  linarith only [g,sq,m]

theorem mirror (h : Marked s d k a b x) : Marked s d k (-a) (-b) (-x) := by
  obtain ⟨c,y,z,ab,bc,ca,hx,hy,hz,w⟩ := h
  refine ⟨-c,-y,-z,?_⟩
  simp only [Turn,UnitDir,DiskTest,inner_neg_left,inner_neg_right,neg_neg,advance,smul_neg,
    ← neg_add,neg_eq_zero] at *
  exact ⟨ab,bc,ca,hx,hy,hz,w⟩

theorem mirrored : det (-a) (-b) (-x) = -det a b x := by
  simp [det]
  ring

theorem both (hd : 0 < d) (hs : d < s) (hk : 2 ≤ k) (h : Closes s d (word 1 k k)) :
    ∃ a b x, Marked s d k a b x ∧ Marked s d k (-a) (-b) (-x) ∧
      det a b x < 0 ∧ 0 < det (-a) (-b) (-x) := by
  obtain ⟨a,b,x,u⟩ := (marked_iff hd).mp h
  rcases (locked hd hs hk u).lt_or_gt with l|r
  · exact ⟨a,b,x,u,mirror u,l,by rw [mirrored]; linarith⟩
  exact ⟨-a,-b,-x,mirror u,mirror (mirror u),by rw [mirrored]; linarith,
    by rw [mirrored,mirrored]; linarith⟩

/-- Lengths can even change along the motion. Continuity is needed only
for the three observed vectors, with the same marked site throughout. -/
theorem no_crossing (hk : 2 ≤ k) (A B X : ℝ → V)
    (ha : ContinuousOn A (Set.Icc 0 1)) (hb : ContinuousOn B (Set.Icc 0 1))
    (hx : ContinuousOn X (Set.Icc 0 1))
    (ok : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ s d, 0 < d ∧ d < s ∧ Marked s d k (A t) (B t) (X t))
    (l : det (A 0) (B 0) (X 0) < 0) (r : 0 < det (A 1) (B 1) (X 1)) : False := by
  have g : ContinuousOn (fun t => det (A t) (B t) (X t)) (Set.Icc 0 1) := by
    unfold det
    fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) g
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨l.le,r.le⟩)
  obtain ⟨s,d,hd,hs,h⟩ := ok t ht
  exact locked hd hs hk h e

assert_kernel_only tilt
assert_kernel_only locked
assert_kernel_only both
assert_kernel_only no_crossing
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
