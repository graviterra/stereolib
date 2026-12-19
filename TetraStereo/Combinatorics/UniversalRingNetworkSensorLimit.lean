import TetraStereo.Combinatorics.UniversalRingNetworkSensorRadius

/-!
# The fixed-bank critical error and the equality case

This radius is distinct from the optimal redesign error on a fixed
shape. It governs retention when the geometry changes and the bank
stays fixed. Strict versus weak inequalities matter at equality.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
variable {I J : Type} [Finite J] {R : J → J → Prop} {T : Set ℝ} {r m : ℝ}

def Critical (R : J → J → Prop) (T : Set ℝ) (D : J → ℝ) (m : ℝ) :=
  clearance R T D m ∧ ∃ t ∈ T, ∃ i, moved R i ∧ |D i - t| = m

theorem critical_exists (D : J → ℝ) (fin : T.Finite) (cuts : T.Nonempty)
    (active : ∃ i, moved R i) : ∃ m, Critical R T D m := by
  let M := {i | moved R i}
  obtain ⟨t,u⟩ := cuts
  obtain ⟨i,v⟩ := active
  let s := T ×ˢ M
  have a : s.Finite := fin.prod (Set.toFinite _)
  have n : a.toFinset.Nonempty := ⟨(t,i),a.mem_toFinset.mpr ⟨u,v⟩⟩
  obtain ⟨⟨w,k⟩,e,z⟩ := a.toFinset.exists_min_image (fun x => |D x.2 - x.1|) n
  obtain ⟨b,c⟩ := a.mem_toFinset.mp e
  exact ⟨|D k - w|,fun y h j f => z (y,j) (a.mem_toFinset.mpr ⟨h,f⟩),w,b,k,c,rfl⟩

variable [Finite I] {A : (I → V) → Prop} {bond : I → I → Prop}
  {B : Set (Perm I)} {p : I → V} {read : (I → V) → J → ℝ}

theorem phase (ct : ContinuousAt read p) (base : agrees R T (read p))
    (fin : T.Finite) (h : 0 < r) (critical : Critical R T (read p) m) :
    persists bond p A B read R T r ↔
    (r < m ∧ (∃ᶠ q in 𝓝 p, legal bond p A q ∧ loses B q)) ∨
    (r = m ∧ ∃ P ∈ (identities (germ bond p A (fun q =>
      touching R T (read p) m (read q)))).minimalPrimes, Disjoint B (forced P)) := by
  rcases lt_trichotomy r m with lt|eq|gt
  · have all := fun t b i a => lt.trans_le (critical.1 t b i a)
    simp only [strictly_inside ct base fin h all,lt,lt.ne,true_and,false_and,or_false]
  · subst r
    simp only [radius_iff ct base fin h,critical.1,lt_self_iff_false,false_and,true_and,
      false_or]
  obtain ⟨t,b,i,a,u⟩ := critical.2
  have no : ¬ clearance R T (read p) r :=
    fun c => gt.not_ge ((c t b i a).trans_eq u)
  simp only [radius_iff ct base fin h,no,gt.not_gt,gt.ne',false_and,or_self]

/-- A near-side tie on just one fixed bond rules out retention at equality. -/
theorem locked_near {R : I × I → I × I → Prop}
    (base : agrees R T (table p)) (fin : T.Finite) (h : 0 < r)
    {i j : I} (b : bond i j) (active : moved R (i,j)) (tie : table p (i,j) + r ∈ T) :
    ¬ persists bond p A B table R T r := by
  rw [radius_iff continuous_table.continuousAt base fin h,← survival]
  intro w
  obtain ⟨q,⟨ok,a⟩,_⟩ := w.2.exists
  have lt := (a _ tie _ active).1 rfl
  exact (ok.1 i j b).not_lt lt

/-- If all limiting readings are on the far side and fixed by bonds,
the endpoint survives whenever simultaneous geometric loss is possible. -/
theorem locked_far {R : I × I → I × I → Prop}
    (base : agrees R T (table p)) (fin : T.Finite) (h : 0 < r)
    (room : clearance R T (table p) r)
    (far : ∀ t ∈ T, ∀ x, moved R x → |table p x - t| = r →
      t ≤ table p x ∧ bond x.1 x.2) :
    persists bond p A B table R T r ↔ ∃ᶠ q in 𝓝 p, legal bond p A q ∧ loses B q := by
  rw [radius_iff continuous_table.continuousAt base fin h,← survival]
  refine ⟨fun w => w.2.mono fun _ a => ⟨a.1.1,a.2⟩,
    fun w => ⟨room,w.mono fun q a => ⟨⟨a.1,?_⟩,a.2⟩⟩⟩
  rintro t u ⟨i,j⟩ v
  constructor
  · intro e
    have eq : |table p (i,j) - t| = r := by rw [abs_of_neg (by linarith)]; linarith
    have b := (far t u (i,j) v eq).1
    linarith
  intro e
  have eq : |table p (i,j) - t| = r := by rw [abs_of_pos (by linarith)]; linarith
  exact (a.1.1 i j (far t u (i,j) v eq).2).ge

assert_kernel_only critical_exists
assert_kernel_only phase
assert_kernel_only locked_near
assert_kernel_only locked_far
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
