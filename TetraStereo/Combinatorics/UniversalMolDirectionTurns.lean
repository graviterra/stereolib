import TetraStereo.Combinatorics.UniversalMolDirectionCycle
import TetraStereo.Combinatorics.UniversalStereo

/-!
# Every matching of selected ring-carrier geometries on a polygon of size at least five

Number the vertices from 0 to m after cutting at an unlabelled edge. Place
vertex i at (i, 2i² + εᵢ, 0). Raise one interior endpoint of each E edge
by 5, leaving both endpoints of each Z edge fixed. The baseline turn is
4, so a raised vertex has a strict negative turn even with one raised
neighbour. The matching prevents three successive raised vertices.
The smallest baseline gap under the closing chord is 2(m−1) ≥ 6.

Only the two ring neighbours of each axis are selected. There are no
bond length, angle, steric, energy, valence or CIP-priority assumptions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection.Turns

open HexagonStrip
open scoped InnerProductSpace

abbrev Labels := ℕ → Option Geometry

/-- The labelled edges i → i+1 form a matching. The closing edge m → 0
is unlabelled. No restriction is placed on gaps between labelled edges. -/
def Matching (m : ℕ) (w : Labels) : Prop :=
  ∀ i g, w i = some g → i < m ∧ w (i+1) = none

def raised (w : Labels) (i : ℕ) : Bool :=
  decide (i ≠ 0 ∧ (w i = some .E ∨ i = 1 ∧ w 0 = some .E))

def grid (w : Labels) (i : ℕ) : Fin 3 → ℕ :=
  ![i,2*i^2 + (if raised w i then 5 else 0),0]

noncomputable section

def liftY (w : Labels) (i : ℕ) : ℝ := if raised w i then 5 else 0
def pose (w : Labels) (i : ℕ) : V := !₂[(i:ℝ),2*(i:ℝ)^2 + liftY w i,0]

theorem pose_grid (w : Labels) (i : ℕ) (k : Fin 3) :
    pose w i k = (grid w i k : ℝ) := by
  fin_cases k <;> simp [pose,grid,liftY]

def prev (m i : ℕ) := if i = 0 then m else i-1
def foll (m i : ℕ) := if i = m then 0 else i+1

def turn (m : ℕ) (p : ℕ → V) (i : ℕ) : ℝ :=
  cp (p i - p (prev m i)) (p (foll m i) - p i) 2

def reading (m i : ℕ) (g : Geometry) : Constraint ℕ :=
  .alkene (prev m i) i (i+1) (foll m (i+1)) g

/-- The dot product of the two axis normals is exactly the product of
the two oriented turns, including axes incident to the cut. -/
theorem reading_iff (m i : ℕ) (g : Geometry) (p : ℕ → V)
    (flat : ∀ j, p j 2 = 0) (hi : i < m) :
    (reading m i g).Holds p ↔ g.sense.accepts (turn m p i * turn m p (i+1)) := by
  have before : prev m (i+1) = i := by simp [prev]
  have after : foll m i = i+1 := if_neg hi.ne
  unfold reading
  rw [Constraint.Holds,alkene_iff]
  have product :
      ⟪cp (p (i+1)-p i) (p (prev m i)-p i),
        cp (p (i+1)-p i) (p (foll m (i+1))-p (i+1))⟫_ℝ =
      turn m p i * turn m p (i+1) := by
    simp [turn,before,after,cp,flat,PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  rw [product]
  simp [det,flat]

variable {m : ℕ} {w : Labels}

private theorem ends (hm : 4 ≤ m) (hw : Matching m w) :
    liftY w 0 = 0 ∧ liftY w m = 0 := by
  have no : w m ≠ some .E := fun h => (lt_irrefl m) (hw m .E h).1
  simp [liftY,raised,no,show m ≠ 1 by omega]

private theorem no_three (hw : Matching m w) (j : ℕ)
    (l : raised w j = true) (a : raised w (j+1) = true)
    (r : raised w (j+2) = true) : False := by
  simp only [raised,decide_eq_true_eq] at l a r
  have x := a.2.resolve_right fun h => l.1 (by omega)
  have y := r.2.resolve_right fun h => by omega
  rw [(hw _ _ x).2] at y
  contradiction

private theorem marked (hw : Matching m w) (i : ℕ) (g : Geometry) (h : w i = some g) :
    (raised w i = raised w (i+1) ↔ g = .Z) := by
  have next := (hw i g h).2
  by_cases z : i = 0
  · subst i
    cases g <;> simp [raised,h,next]
  have no : ¬(i = 1 ∧ w 0 = some .E) := by
    rintro ⟨rfl,f⟩
    exact (show some g ≠ none by simp) (h.symm.trans (hw _ _ f).2)
  cases g <;> simp [raised,h,next,z,no]

private def gap (m : ℕ) (v : V) : ℝ := 2*(m:ℝ)*v 0 - v 1

private theorem below (hm : 4 ≤ m) (w : Labels) (j : ℕ) (lo : 0 < j) (hi : j < m) :
    0 < gap m (pose w j) := by
  have a : (1:ℝ) ≤ j := by exact_mod_cast lo
  have b : (j:ℝ)+1 ≤ m := by exact_mod_cast hi
  have c : (4:ℝ) ≤ m := by exact_mod_cast hm
  have bound : liftY w j ≤ 5 := by unfold liftY; split <;> norm_num
  simp [gap,pose]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

private theorem cap_turns (hm : 4 ≤ m) (hw : Matching m w) :
    0 < turn m (pose w) 0 ∧ 0 < turn m (pose w) m := by
  obtain ⟨a,b⟩ := ends hm hw
  have nz : m ≠ 0 := by omega
  have p : 0 < (m:ℝ) := by positivity
  have t : turn m (pose w) 0 = (m:ℝ)*gap m (pose w 1) ∧
      turn m (pose w) m = (m:ℝ)*gap m (pose w (m-1)) := by
    constructor <;> simp [turn,prev,foll,Ne.symm nz,nz,pose,cp,gap,a,b] <;> ring
  rw [t.1,t.2]
  exact ⟨mul_pos p (below hm w _ (by omega) (by omega)),
    mul_pos p (below hm w _ (by omega) (by omega))⟩

private theorem inside_turn (w : Labels) (j : ℕ) (hi : j+1 < m) :
    turn m (pose w) (j+1) =
      4 + liftY w j + liftY w (j+2) - 2 * liftY w (j+1) := by
  simp [turn,prev,foll,hi.ne,cp,pose]
  ring

/-- The strict turns, read directly from the actual coordinates. -/
theorem signs (hm : 4 ≤ m) (hw : Matching m w) (i : ℕ) (hi : i ≤ m) :
    if raised w i then turn m (pose w) i < 0 else 0 < turn m (pose w) i := by
  by_cases last : i = m
  · subst i
    have h := (ends hm hw).2
    unfold liftY at h
    split at h
    · norm_num at h
    rename_i unraised
    rw [if_neg unraised]
    exact (cap_turns hm hw).2
  cases i with
  | zero => simpa [raised] using (cap_turns hm hw).1
  | succ j =>
    rw [inside_turn _ _ (lt_of_le_of_ne hi last)]
    have n := no_three hw j
    cases l : raised w j <;> cases a : raised w (j+1) <;> cases r : raised w (j+2) <;>
      simp [l,a,r] at n <;> norm_num [liftY,l,a,r]

theorem realizes_edge (hm : 4 ≤ m) (hw : Matching m w) (i : ℕ) (g : Geometry)
    (h : w i = some g) : (reading m i g).Holds (pose w) := by
  have hi := (hw i g h).1
  rw [reading_iff _ _ _ _ (fun _ => rfl) hi]
  have a := signs hm hw i hi.le
  have b := signs hm hw (i+1) hi
  have c := marked hw i g h
  cases g <;> cases l : raised w i <;> cases r : raised w (i+1) <;>
    simp [l,r,Geometry.sense,Sense.accepts] at a b c ⊢ <;>
    first | exact mul_pos a b | exact mul_pos_of_neg_of_neg a b |
      exact mul_neg_of_neg_of_pos a b | exact mul_neg_of_pos_of_neg a b

/-- A simple polygon, with explicit intersection parameters even for
adjacent closed segments. Point values beyond m are ignored. -/
structure Simple (m : ℕ) (p : ℕ → V) : Prop where
  distinct : Set.InjOn p (Set.Iic m)
  strict : ∀ i, i ≤ m → turn m p i ≠ 0
  arc : ∀ i j, i < j → j < m → ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    p i + s • (p (i+1)-p i) = p j + t • (p (j+1)-p j) →
    i+1 = j ∧ s = 1 ∧ t = 0
  cap : ∀ i, i < m → ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    p i + s • (p (i+1)-p i) = p m + t • (p 0-p m) →
    (i = 0 ∧ s = 0 ∧ t = 1) ∨ (i+1 = m ∧ s = 1 ∧ t = 0)

theorem Simple.separated {p : ℕ → V} (h : Simple m p) (i j : ℕ)
    (apart : i+1 < j) (hj : j ≤ m) (cut : j = m → 0 < i) :
    Separated (p i) (p (i+1)) (p j) (p (foll m j)) := by
  intro s t hs ht eq
  rcases hj.eq_or_lt with rfl | lt
  · rw [foll,if_pos rfl] at eq
    rcases h.cap i (by omega) s t hs ht eq with h0 | hm <;> omega
  rw [foll,if_neg lt.ne] at eq
  exact apart.ne (h.arc i j (by omega) lt s t hs ht eq).1

private theorem along (m : ℕ) (p q : V) (s : ℝ) :
    gap m (p + s • (q-p)) = (1-s)*gap m p + s*gap m q := by
  simp [gap]
  ring

/-- The increasing x coordinates separate the arc. The linear functional
measuring the vertical gap separates the entire arc from the closing segment,
apart from its two endpoints. -/
theorem simple (hm : 4 ≤ m) (hw : Matching m w) : Simple m (pose w) := by
  constructor
  · intro i _ j _ eq
    have x := congrArg (fun v : V => v 0) eq
    simpa [pose] using x
  · intro i hi
    have t := signs hm hw i hi
    split at t
    · exact t.ne
    · exact t.ne'
  · intro i j lt _ s t hs ht eq
    have x := congrArg (fun v : V => v 0) eq
    simp [pose] at x
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
    have hj : (i:ℝ)+1 = j := by linarith [hs.2,ht.1]
    exact ⟨by exact_mod_cast hj,by linarith [hs.2,ht.1],by linarith [hs.2,ht.1]⟩
  intro i lt s t hs _ eq
  obtain ⟨a,b⟩ := ends hm hw
  have u : gap m (pose w 0) = 0 := by simp [gap,pose,a]
  have v : gap m (pose w m) = 0 := by simp [gap,pose,b]; ring
  have x := congrArg (fun v : V => v 0) eq
  simp [pose] at x
  have y := congrArg (gap m) eq
  rw [along,along,u,v,mul_zero,mul_zero,add_zero] at y
  have pos : 0 < (m:ℝ) := by positivity
  by_cases first : i = 0
  · subst i
    rw [u,mul_zero,zero_add] at y
    have z := (mul_eq_zero.mp y).resolve_right (below hm w 1 (by omega) (by omega)).ne'
    refine .inl ⟨rfl,z,mul_left_cancel₀ pos.ne' ?_⟩
    norm_num at x
    linarith
  have left := below hm w i (by omega) lt
  by_cases last : i+1 = m
  · rw [last,v,mul_zero,add_zero] at y
    have z := (mul_eq_zero.mp y).resolve_right left.ne'
    have hh : (i:ℝ)+1 = m := by exact_mod_cast last
    exact .inr ⟨last,by linarith,mul_left_cancel₀ pos.ne' (by linarith)⟩
  have right := below hm w (i+1) (by omega) (by omega)
  have h : 0 < (1-s)*gap m (pose w i) + s*gap m (pose w (i+1)) := by
    rcases hs.1.eq_or_lt with z | z
    · rw [← z]
      simpa using left
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) left.le) (mul_pos z right)
  exact False.elim (h.ne' y)

/-- One integer planar witness for every requested edge in the same polygon. -/
theorem polygon (hm : 4 ≤ m) (hw : Matching m w) :
    Simple m (pose w) ∧ (∀ i, pose w i 2 = 0) ∧
      ∀ i g, w i = some g → (reading m i g).Holds (pose w) :=
  ⟨simple hm hw,fun _ => rfl,realizes_edge hm hw⟩

/-- Alternating cycles with no auxiliary vertices. -/
def alternating (gs : List Geometry) : Labels :=
  fun i => if i % 2 = 0 then gs[i/2]? else none

theorem matching_alternating (gs : List Geometry) :
    Matching (2*gs.length-1) (alternating gs) := by
  intro i g h
  unfold alternating at h ⊢
  split at h
  · have hi := (List.getElem?_eq_some_iff.mp h).choose
    rw [if_neg (by omega)]
    exact ⟨by omega,rfl⟩
  contradiction

/-- All words of length at least three admit a simple geometry. The cyclic
shared-mark encoding exists on precisely the even-Z half of those words. -/
theorem alternating_polygon (gs : List Geometry) (h : 3 ≤ gs.length) :
    let m := 2*gs.length-1
    let p := pose (alternating gs)
    Simple m p ∧ (∀ i, p i 2 = 0) ∧
      (∀ i : Fin gs.length, (reading m (2*i.val) gs[i]).Holds p) ∧
      ((∃ ms, Cycle.Spells gs ms) ↔ gs.count .Z % 2 = 0) := by
  obtain ⟨s,f,e⟩ := polygon (by omega) (matching_alternating gs)
  refine ⟨s,f,?_,Cycle.exists_iff gs⟩
  intro i
  apply e
  have d : 2*i.val/2 = i.val := by omega
  simp [alternating,d]

end

assert_kernel_only pose_grid
assert_kernel_only reading_iff
assert_kernel_only signs
assert_kernel_only realizes_edge
assert_kernel_only Simple.separated
assert_kernel_only simple
assert_kernel_only polygon
assert_kernel_only matching_alternating
assert_kernel_only alternating_polygon

end TetraStereo.Combinatorics.UniversalStereo.MolDirection.Turns
