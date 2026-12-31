import TetraStereo.Combinatorics.UniversalMolDirectionTurns
import TetraStereo.Combinatorics.UniversalMolDirectionGeometry

/-!
# Two carriers at every alkene end in a single embedded polygon

Give every carbon i one pendant site Hᵢ. Its bond vector is a small
negative multiple of the sum of the two ring bond vectors at i. This
places the carbon inside its three-neighbour triangle. In particular
the new bond is not collinear with the old single bond.

For the integer polygon, every interior pendant has constant x and
the two cut pendants point strictly outside the x range. A single
scale in (0,1/6) works independently of the word and polygon size.
For m+1 vertices the sharp positive range uniform in the labels
is (0,(2m−7)/6). At the threshold a pendant can touch the chord.
The conclusion is about segment incidence and carrier geometry. It
does not impose physical bond lengths, angles or nonbonded distances.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection.Pendants
open HexagonStrip Turns
open private gap ends from TetraStereo.Combinatorics.UniversalMolDirectionTurns

noncomputable section

def tip (m : ℕ) (p : ℕ → V) (ε : ℝ) (i : ℕ) : V :=
  p i + (-ε) • ((p (prev m i) - p i) + (p (foll m i) - p i))

def point (p q : ℕ → V) (i : ℕ) (s : ℝ) : V := p i + s • (q i - p i)

/-- The three bond vectors sum to zero with strictly positive weights
when ε is positive. -/
theorem balance (m : ℕ) (p : ℕ → V) (ε : ℝ) (i : ℕ) :
    (1+2*ε) • p i = ε • p (prev m i) + ε • p (foll m i) + tip m p ε i := by
  unfold tip
  module

def Site (m : ℕ) (p q : ℕ → V) (i : ℕ) (g : Geometry) : Prop :=
  Four g (p (i+1)-p i)
    (p (prev m i)-p i) (q i-p i)
    (p (foll m (i+1))-p (i+1)) (q (i+1)-p (i+1))

variable {m : ℕ} {w : Labels} {p q : ℕ → V} {ε : ℝ}

private theorem change (a u : V) (r : ℝ) (hx : cp a u ≠ 0) (pos : 0 < ε) :
    Alkene .E a u ((-ε) • (u + r • a)) := by
  refine ⟨hx,-ε,?_,neg_lt_zero.mpr pos⟩
  ext k
  fin_cases k <;> simp [cp] <;> ring

/-- This local extension works in three dimensions for any ring whose
selected carriers already realize the given planar reading. -/
theorem complete_site (pos : 0 < ε) {i : ℕ} (hi : i < m) {g : Geometry}
    (h : (Turns.reading m i g).Holds p) : Site m p (tip m p ε) i g := by
  rw [Turns.reading,Constraint.Holds] at h
  rw [Site,four_iff]
  refine ⟨h,?_,?_⟩
  · have x := change _ _ 1 h.nondegenerate.2.1 pos
    simpa [tip,foll,hi.ne] using x
  have y := change _ _ (-1) h.nondegenerate.2.2 pos
  have eq : tip m p ε (i+1) - p (i+1) =
      (-ε) • (p (foll m (i+1)) - p (i+1) + (-1:ℝ) • (p (i+1)-p i)) := by
    simp only [tip,add_sub_cancel_left,prev,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    module
  rw [eq]
  exact y

/-- All unordered pairs of edges are covered. `ring` handles two ring
edges, `apart` two different pendant edges and `contact` a pendant with
any ring edge. Contact includes the two endpoint cases at the cut. -/
structure Embedded (m : ℕ) (p q : ℕ → V) : Prop where
  ring : Simple m p
  branch : ∀ i, i ≤ m → Function.Injective (point p q i)
  apart : ∀ i j, i ≤ m → j ≤ m → i ≠ j → Separated (p i) (q i) (p j) (q j)
  contact : ∀ i j, i ≤ m → j ≤ m → ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    point p q i s = p j + t • (p (foll m j) - p j) →
    s = 0 ∧ ((i = j ∧ t = 0) ∨ (i = foll m j ∧ t = 1))

/-- The two copies of the vertex set (ring and pendant) are jointly injective. -/
theorem Embedded.distinct (h : Embedded m p q) :
    Function.Injective (fun a : Fin (m+1) × Bool =>
      if a.2 then q a.1.val else p a.1.val) := by
  let u : Bool → ℝ := fun b => if b then 1 else 0
  have inI (b : Bool) : u b ∈ Set.Icc (0:ℝ) 1 := by cases b <;> norm_num [u]
  have f (i : ℕ) (b : Bool) : (if b then q i else p i) = point p q i (u b) := by
    cases b <;> simp [point,u]
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  change (if b then q i else p i) = (if c then q j else p j) at eq
  rw [f,f] at eq
  have same : i = j := by
    by_contra ne
    exact h.apart i j (by omega) (by omega)
      (fun e => ne (Fin.ext e)) _ _ (inI b) (inI c) eq
  subst j
  have e := h.branch i (by omega) eq
  cases b <;> cases c <;> simp [u] at e ⊢

private theorem branch_inj (pos : 0 < ε) (h : Simple m p) (i : ℕ) (hi : i ≤ m) :
    Function.Injective (point p (tip m p ε) i) := by
  have d : (p (prev m i)-p i)+(p (foll m i)-p i) ≠ 0 := by
    intro cancel
    have e : p i - p (prev m i) = p (foll m i) - p i := by
      rw [← neg_sub]
      exact neg_eq_of_add_eq_zero_right cancel
    apply h.strict i hi
    rw [turn,e]
    simp [cp,mul_comm]
  have ne : tip m p ε i - p i ≠ 0 := by
    rw [tip,add_sub_cancel_left]
    exact smul_ne_zero (neg_ne_zero.mpr pos.ne') d
  intro s t eq
  exact (smul_left_inj ne).mp (add_left_cancel eq)

private abbrev branch (m : ℕ) (w : Labels) (ε : ℝ) :=
  point (pose w) (tip m (pose w) ε)

private theorem first_x (hm : 4 ≤ m) (w : Labels) (ε s : ℝ) :
    branch m w ε 0 s 0 = -s*ε*((m:ℝ)+1) := by
  simp [branch,point,tip,prev,foll,show 0 ≠ m by omega,pose]
  ring

private theorem last_x (hm : 4 ≤ m) (w : Labels) (ε s : ℝ) :
    branch m w ε m s 0 = (m:ℝ) + s*ε*((m:ℝ)+1) := by
  simp [branch,point,tip,prev,foll,show m ≠ 0 by omega,pose,Nat.cast_sub (by omega : 1 ≤ m)]
  ring

private theorem inside_x (w : Labels) (ε s : ℝ) (i : ℕ) (lo : 0 < i) (hi : i < m) :
    branch m w ε i s 0 = i := by
  simp [branch,point,tip,prev,foll,lo.ne',hi.ne,pose,Nat.cast_sub lo]

private theorem outside (hm : 4 ≤ m) (w : Labels) (pos : 0 < ε)
    (i : ℕ) (hi : i ≤ m) (s : ℝ) (hs : 0 ≤ s) :
    (i < m → branch m w ε i s 0 ≤ i) ∧ (0 < i → (i:ℝ) ≤ branch m w ε i s 0) := by
  by_cases z : i = 0
  · subst i
    rw [first_x hm]
    simp only [Nat.cast_zero,lt_self_iff_false,false_implies,and_true,neg_mul]
    intro _
    exact neg_nonpos.mpr (by positivity)
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [last_x hm]
    exact ⟨by intro bad; omega,fun _ => le_add_of_nonneg_right (by positivity)⟩
  rw [inside_x _ _ _ _ (by omega) e]
  simp

private theorem pinned (hm : 4 ≤ m) (w : Labels) (pos : 0 < ε)
    (i : ℕ) (hi : i ≤ m) (s : ℝ) (hs : 0 ≤ s)
    (x : branch m w ε i s 0 ∈ Set.Icc (0:ℝ) m) : branch m w ε i s 0 = i := by
  obtain ⟨left,right⟩ := outside hm w pos i hi s hs
  apply le_antisymm
  · rcases hi.eq_or_lt with rfl|lt
    · exact x.2
    exact left lt
  by_cases z : i = 0
  · simpa [z] using x.1
  exact right (by omega)

private theorem away (hm : 4 ≤ m) (w : Labels) (pos : 0 < ε)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (ne : i ≠ j) :
    Separated (pose w i) (tip m (pose w) ε i) (pose w j) (tip m (pose w) ε j) := by
  intro s t hs ht eq
  have same : branch m w ε i s 0 = branch m w ε j t 0 := congrArg (fun v : V => v 0) eq
  obtain ⟨a,b⟩ := outside hm w pos i hi s hs.1
  obtain ⟨c,d⟩ := outside hm w pos j hj t ht.1
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (Nat.cast_lt.mpr lt : (i:ℝ) < j).not_ge
      ((d (by omega)).trans (same ▸ (a (by omega))))
  exact (Nat.cast_lt.mpr lt : (j:ℝ) < i).not_ge
    ((b (by omega)).trans (same.symm ▸ (c (by omega))))

private theorem lift_bounds (w : Labels) (i : ℕ) : liftY w i ∈ Set.Icc (0:ℝ) 5 := by
  unfold liftY
  split <;> norm_num

def threshold (m : ℕ) : ℝ := (2*(m:ℝ)-7)/6

theorem threshold_bound (hm : 4 ≤ m) : 1/6 ≤ threshold m := by
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  unfold threshold
  linarith

/-- Every interior root has a gap of at least 2m−7 below the chord. Its
pendant moves up by at most 6ε or increases that gap. -/
private theorem inside_gap (w : Labels) (he : ε ∈ Set.Ioo (0:ℝ) (threshold m))
    (i : ℕ) (lo : 0 < i) (hi : i < m) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < gap m (branch m w ε i s) := by
  have a : (1:ℝ) ≤ i := by exact_mod_cast lo
  have b : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have g : 2*(m:ℝ)-7 ≤ gap m (pose w i) := by
    simp [gap,pose]
    nlinarith [(lift_bounds w i).2,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have e : gap m (branch m w ε i s) = gap m (pose w i) +
      s*ε*(4 + liftY w (i-1) + liftY w (i+1) - 2 * liftY w i) := by
    simp [gap,branch,point,tip,prev,foll,lo.ne',hi.ne,pose,Nat.cast_sub lo]
    ring
  have h : -6 ≤ 4 + liftY w (i-1) + liftY w (i+1) - 2 * liftY w i := by
    linarith [(lift_bounds w (i-1)).1,(lift_bounds w (i+1)).1,(lift_bounds w i).2]
  rw [e]
  have t := mul_le_of_le_one_left he.1.le hs.2
  have bound : ε < (2*(m:ℝ)-7)/6 := he.2
  linarith only [bound,t,g,mul_le_mul_of_nonneg_left h (mul_nonneg hs.1 he.1.le)]

private theorem identify (hm : 4 ≤ m) (hw : Matching m w) (he : ε ∈ Set.Ioo (0:ℝ) (threshold m))
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (s t : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : branch m w ε i s = pose w j + t • (pose w (foll m j) - pose w j)) :
    (i = j ∧ t = 0) ∨ (i = foll m j ∧ t = 1) := by
  have x : branch m w ε i s 0 = (j:ℝ) + t * ((foll m j:ℝ) - j) := by
    rw [eq]
    simp [pose]
  by_cases last : j = m
  · subst j
    rw [foll,if_pos rfl] at x eq ⊢
    rw [Nat.cast_zero,zero_sub,mul_neg] at x
    have r := pinned hm w he.1 i hi s hs.1 (by
      rw [x]
      exact ⟨by linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) ht.2],
        by linarith [mul_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) m)]⟩)
    have mp : 0 < (m:ℝ) := by positivity
    by_cases iz : i = 0
    · subst i
      rw [Nat.cast_zero] at r
      exact .inr ⟨rfl,mul_right_cancel₀ mp.ne' (by linarith)⟩
    rcases hi.eq_or_lt with e|e
    · rw [e] at r x
      exact .inl ⟨e,mul_right_cancel₀ mp.ne' (by linarith)⟩
    have y := inside_gap w he i (by omega) e s hs
    obtain ⟨a,b⟩ := ends hm hw
    rw [eq] at y
    simp [gap,pose,a,b] at y
    exfalso
    linarith
  rw [foll,if_neg last] at x ⊢
  have jb : (j:ℝ)+1 ≤ m := by exact_mod_cast (lt_of_le_of_ne hj last)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] at x
  have r := pinned hm w he.1 i hi s hs.1 (by
    rw [x]
    exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1,by linarith [ht.2]⟩)
  have l : j ≤ i := by exact_mod_cast (show (j:ℝ) ≤ i by linarith [ht.1])
  have u : i ≤ j+1 := by exact_mod_cast (show (i:ℝ) ≤ j+1 by linarith [ht.2])
  rcases (show i = j ∨ i = j+1 by omega) with e|e
  · rw [e] at r x
    exact .inl ⟨e,by linarith⟩
  rw [e] at r x
  rw [Nat.cast_add,Nat.cast_one] at r
  exact .inr ⟨e,by linarith⟩

theorem embedded_below (hm : 4 ≤ m) (hw : Matching m w) (he : ε ∈ Set.Ioo (0:ℝ) (threshold m)) :
    Embedded m (pose w) (tip m (pose w) ε) := by
  have ring := simple hm hw
  refine ⟨ring,branch_inj he.1 ring,away hm w he.1,?_⟩
  intro i j hi hj s t hs ht eq
  have hit := identify hm hw he i j hi hj s t hs ht eq
  refine ⟨branch_inj he.1 ring i hi ?_,hit⟩
  rw [eq]
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [point]

theorem embedded (hm : 4 ≤ m) (hw : Matching m w) (he : ε ∈ Set.Ioo (0:ℝ) (1/6)) :
    Embedded m (pose w) (tip m (pose w) ε) :=
  embedded_below hm hw ⟨he.1,he.2.trans_le (threshold_bound hm)⟩

/-- At or above the boundary the chord passes through the first pendant
whenever the first interior site is raised and its next neighbour is not. -/
theorem hits_chord (hm : 4 ≤ m) (hw : Matching m w) (a : raised w 1 = true)
    (b : raised w 2 = false) (large : threshold m ≤ ε) :
    ¬ Embedded m (pose w) (tip m (pose w) ε) := by
  intro emb
  have mt : 0 < threshold m := lt_of_lt_of_le (by norm_num) (threshold_bound hm)
  have ep := mt.trans_le large
  have mm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mp : 0 < (m:ℝ) := by positivity
  have s : threshold m/ε ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos mt ep).le,(div_le_one ep).mpr large⟩
  have t : 1-1/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one mp).mpr mm),sub_le_self _ (by positivity)⟩
  obtain ⟨z,last⟩ := ends hm hw
  have one : liftY w 1 = 5 := if_pos a
  have two : liftY w 2 = 0 := if_neg (by simp [b])
  have eq : branch m w ε 1 (threshold m/ε) =
      pose w m + (1-1/(m:ℝ)) • (pose w (foll m m) - pose w m) := by
    ext k
    fin_cases k <;>
      norm_num [branch,point,tip,threshold,prev,foll,show 1 ≠ m by omega,pose,z,last,one,two] <;>
      field_simp <;> ring
  have bad := (emb.contact 1 m (by omega) le_rfl _ _ s t eq).1
  exact (div_pos mt ep).ne' bad

/-- An exact scale bound for the coordinate construction, uniform over
all matchings of a fixed polygon. This is a bound on this drawing family. -/
theorem uniform_iff (hm : 4 ≤ m) (pos : 0 < ε) :
    (∀ w, Matching m w → Embedded m (pose w) (tip m (pose w) ε)) ↔ ε < threshold m := by
  refine ⟨?_,fun lt w hw => embedded_below hm hw ⟨pos,lt⟩⟩
  intro all
  let first : Labels := fun i => if i = 0 then some .E else none
  have hw : Matching m first := by
    intro i g h
    by_cases z : i = 0
    · subst i
      exact ⟨by omega,rfl⟩
    simp [first,z] at h
  exact lt_of_not_ge fun large => hits_chord hm hw rfl rfl large (all first hw)

/-- The same sharp threshold persists for fully alternating words.
Already the prefix E,Z gives the upper bound, whatever follows. -/
theorem alternating_uniform_iff (n : ℕ) (h : 3 ≤ n) (pos : 0 < ε) :
    let m := 2*n-1
    (∀ gs : List Geometry, gs.length = n →
      Embedded m (pose (alternating gs)) (tip m (pose (alternating gs)) ε)) ↔
      ε < threshold m := by
  have hm : 4 ≤ 2*n-1 := by omega
  constructor
  · intro all
    let gs : List Geometry := .E :: .Z :: List.replicate (n-2) .E
    have len : gs.length = n := by simp [gs]; omega
    have hw := matching_alternating gs
    rw [len] at hw
    exact lt_of_not_ge fun large => hits_chord hm hw rfl rfl large (all gs len)
  intro lt gs len
  have hw := matching_alternating gs
  rw [len] at hw
  exact embedded_below hm hw ⟨pos,lt⟩

/-- Every matched axis is read with both carriers at each end. -/
theorem polygon (hm : 4 ≤ m) (hw : Matching m w) (he : ε ∈ Set.Ioo (0:ℝ) (1/6)) :
    Embedded m (pose w) (tip m (pose w) ε) ∧
      (∀ i, pose w i 2 = 0 ∧ tip m (pose w) ε i 2 = 0) ∧
      ∀ i g, w i = some g → Site m (pose w) (tip m (pose w) ε) i g := by
  refine ⟨embedded hm hw he,?_,?_⟩
  · intro i
    simp [tip,pose]
  intro i g h
  exact complete_site he.1 (hw _ _ h).1 (realizes_edge hm hw _ _ h)

/-- An executable rational grid for every additional site at scale 1/16. -/
def gridH (m : ℕ) (w : Labels) (i : ℕ) (k : Fin 3) : ℚ :=
  (18*(grid w i k:ℚ) - grid w (prev m i) k - grid w (foll m i) k)/16

theorem tip_grid (m : ℕ) (w : Labels) (i : ℕ) (k : Fin 3) :
    tip m (pose w) (1/16) i k = (gridH m w i k : ℝ) := by
  simp [tip,gridH,pose_grid]
  ring

/-- One additional site on each of the 2n carbons and all four
geometric readings of each of the n double bonds. -/
theorem alternating_polygon (gs : List Geometry) (h : 3 ≤ gs.length) :
    let m := 2*gs.length-1
    let p := pose (alternating gs)
    let q := tip m p (1/16)
    Embedded m p q ∧ (∀ i, p i 2 = 0 ∧ q i 2 = 0) ∧
      ∀ i : Fin gs.length, Site m p q (2*i.val) gs[i] := by
  obtain ⟨s,f,e⟩ := polygon (by omega) (matching_alternating gs)
    (by norm_num : (1/16:ℝ) ∈ Set.Ioo (0:ℝ) (1/6))
  refine ⟨s,f,?_⟩
  intro i
  apply e
  have d : 2*i.val/2 = i.val := by omega
  simp [alternating,d]

end
assert_kernel_only balance
assert_kernel_only complete_site
assert_kernel_only Embedded.distinct
assert_kernel_only threshold_bound
assert_kernel_only embedded_below
assert_kernel_only embedded
assert_kernel_only hits_chord
assert_kernel_only uniform_iff
assert_kernel_only alternating_uniform_iff
assert_kernel_only polygon
assert_kernel_only tip_grid
assert_kernel_only alternating_polygon
end TetraStereo.Combinatorics.UniversalStereo.MolDirection.Pendants
