import TetraStereo.Combinatorics.UniversalDiamondSearch
import TetraStereo.Combinatorics.UniversalNoCover

/-!
# A local obstruction on diamond-lattice rings

An alternating walk uses one tetrahedral frame and its negative. When
the same letter occurs three steps later, the four-step displacement is
the difference of two frame rays. The two endpoints share a potential
carbon site. The CC screen would make that carbon a common neighbour.
If it is absent, the two forced hydrogen tips are just 5400 pm² apart
in squared distance. This excludes that repeat on any simple cycle of
length at least eight. The proof uses arbitrary actual completions.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

open HexagonCage HexagonHydrogen HexagonStrip HexagonFrame NoCover

def asP (x : Grid) : P := (x.1,x.2.1,x.2.2)

theorem asP_advance (x : Grid) (s : Bool) (a : Fin 4) :
    asP (advance x s a) = asP x + asP (ray s a) := by
  simp [asP,advance]

private theorem gram_table :
    (∀ s a, dot (asP (ray s a)) (asP (ray s a)) = 1) ∧
    (∀ s a b, a ≠ b →
      dot (asP (ray s a)-asP (ray s b)) (asP (ray s a)-asP (ray s b)) = 8/3) ∧
    ∀ s a, asP (ray (!s) a) = -asP (ray s a) := by decide +kernel

noncomputable def vec (f : Axes) (s : Bool) (a : Fin 4) := f.act (asP (ray s a))

theorem unit (f : Axes) (s : Bool) (a : Fin 4) : ‖vec f s a‖^2 = 1 := by
  rw [vec,f.act_sq,gram_table.1]
  norm_num

theorem span (f : Axes) (s : Bool) {a b : Fin 4} (h : a ≠ b) :
    ‖vec f s a - vec f s b‖^2 = 8/3 := by
  rw [vec,vec,← f.act_sub,f.act_sq,gram_table.2.1 _ _ _ h]
  norm_num

theorem opposite (f : Axes) (s : Bool) (a : Fin 4) : vec f (!s) a = -vec f s a := by
  rw [vec,vec,gram_table.2.2,f.act_neg]

def facing (k : ℕ) : Bool := decide (k%2 = 0)

theorem flip (k : ℕ) : facing (k+1) = !facing k := by
  unfold facing
  by_cases h : k%2 = 0
  · simp [h,show (k+1)%2 ≠ 0 by omega]
  simp [h,show (k+1)%2 = 0 by omega]

variable (n : ℕ) [NeZero n]

def node (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ (NeZero.pos n)⟩

private theorem node_shift (k j : ℕ) : node n ((node n k).val+j) = node n (k+j) := by
  apply Fin.ext
  exact Nat.mod_add_mod _ _ _

/-- The local graph properties used by the obstruction. -/
def Shape : Prop := ∀ i : Fin n,
  i ≠ node n (i.val+2) ∧ i ≠ node n (i.val+4) ∧
    ∀ j, bond i j → ¬ bond (node n (i.val+4)) j

instance : Decidable (Shape n) := by unfold Shape; infer_instance

variable {n}

theorem shape_of_eight (h : 8 ≤ n) : Shape n := by
  intro i
  have shift (k : ℕ) (hk : k ≤ 4) :
      (node n (i.val+k)).val = i.val+k ∨ (node n (i.val+k)).val+n = i.val+k := by
    change (i.val+k)%n = i.val+k ∨ (i.val+k)%n+n = i.val+k
    by_cases lt : i.val+k < n
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    right
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val+k),Nat.mod_eq_of_lt (by omega)]
    omega
  have h₂ := shift 2 (by decide)
  have h₄ := shift 4 (by decide)
  refine ⟨by omega,by omega,?_⟩
  intro j h₁ h₂'
  unfold bond NoCover.next at h₁ h₂'
  omega

theorem Shape.shift (hn : Shape n) (k : ℕ) :
    node n k ≠ node n (k+2) ∧ node n k ≠ node n (k+4) ∧
      ∀ j, bond (node n k) j → ¬ bond (node n (k+4)) j := by
  have h := hn (node n k)
  rwa [node_shift,node_shift] at h

def label (w : Fin n → Fin 4) (k : ℕ) := w (node n k)

/-- The spatial hypothesis fixes only the alternating family of step
directions. There is no distinguished origin or handedness of the axes. -/
def Walk (f : Axes) (p : Fin n → V) (w : Fin n → Fin 4) : Prop :=
  ∀ k : ℕ, p (node n (k+1))-p (node n k) = vec f (facing k) (label w k)

variable {p : Fin n → V} {f : Axes} {w : Fin n → Fin 4}
  {hands : List (Hand (Fin n))} {H : V → V → Prop}

theorem Walk.adjacent (h : Walk f p w) (hn : Shape n) (m : Model bond hands p) (k : ℕ) :
    label w k ≠ label w (k+1) := by
  intro e
  have u := h k
  have v := h (k+1)
  rw [flip,opposite,← e] at v
  apply (hn.shift k).1
  apply m.inj
  linear_combination (norm := module) -u - v

/-- Every lattice ray is occupied by a carbon or its own parent's
hydrogen, even when the completion was given without lattice coordinates. -/
theorem Walk.filled (h : Walk f p w) (hn : Shape n) (m : Model bond hands p)
    (c : Completion bond p H) (k : ℕ) (a : Fin 4) :
    Filled (Set.range p) H (p (node n (k+1))) (vec f (facing (k+1)) a) := by
  have u : p (node n k) - p (node n (k+1)) = vec f (facing (k+1)) (label w k) := by
    rw [flip,opposite,← h k,neg_sub]
  have v := h (k+1)
  by_cases ha : label w k = a
  · left
    exact ⟨node n k,by rw [← ha,← u]; abel⟩
  by_cases hb : label w (k+1) = a
  · left
    exact ⟨node n (k+2),by rw [← hb,← v]; abel⟩
  apply c.shells.shells.saturated ⟨node n (k+1),rfl⟩ ⟨node n k,rfl⟩ ⟨node n (k+2),rfl⟩
  rw [u,v]
  exact Tetra.of_spans (unit _ _ _) (unit _ _ _) (unit _ _ _)
    (span f _ (h.adjacent hn m k)) (span f _ ha) (span f _ hb)

omit [NeZero n] in
/-- A shared endpoint of two vacant rays forces a forbidden H–H
contact. A carbon occupying it would have to be a common neighbour. -/
theorem shared_site (m : Model bond hands p) (c : Completion bond p H) {i j : Fin n}
    (ne : i ≠ j) (none : ∀ l, bond i l → ¬ bond j l)
    {r s : V} (hr : ‖r‖^2 = 1) (hs : ‖s‖^2 = 1) (hrs : ‖r-s‖^2 = 8/3)
    (ar : Filled (Set.range p) H (p i) r) (as' : Filled (Set.range p) H (p j) s)
    (e : p i + r = p j + s) : False := by
  have no : ¬ (p i + r ∈ Set.range p) := by
    rintro ⟨l,hl⟩
    have graph := (c.capped m).graph
    exact none l (graph i l (by rw [norm_sub_rev,hl,add_sub_cancel_left,hr]))
      (graph j l (by rw [norm_sub_rev,hl,e,add_sub_cancel_left,hs]))
  have hi := ar.resolve_left no
  have hj := as'.resolve_left (by rw [← e]; exact no)
  have close := c.hh i _ hi j _ hj ne
  have d : tip (p i) r - tip (p j) s = (-45/154:ℝ) • (r-s) := by
    unfold tip
    linear_combination (norm := module) e
  rw [gap_eq,d,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hrs] at close
  norm_num at close

theorem Walk.three_apart (h : Walk f p w) (hn : Shape n) (m : Model bond hands p)
    (c : Completion bond p H) (k : ℕ) : label w (k+1) ≠ label w (k+4) := by
  intro e
  have u := h (k+1)
  have v := h (k+2)
  have z := h (k+3)
  have t := h (k+4)
  have hg := h.filled hn m c (k+4) (label w (k+2))
  have pair := (hn.shift (k+1)).2
  rw [show facing (k+2) = !(facing (k+1)) from flip _,opposite] at v
  rw [show facing (k+3) = facing (k+1) by unfold facing; congr 2;omega] at z
  rw [show facing (k+4) = !(facing (k+1)) by
    rw [show facing (k+4) = !(facing (k+3)) from flip _]
    congr 1; unfold facing; congr 2; omega,opposite,← e] at t
  rw [show facing (k+4+1) = facing (k+1) by unfold facing; congr 2;omega] at hg
  apply shared_site m c pair.1 pair.2 (unit _ _ _) (unit _ _ _)
    (span f _ (h.adjacent hn m (k+2)).symm) (h.filled hn m c k (label w (k+3))) hg
  linear_combination (norm := module) -u - v - z - t

assert_kernel_only Walk.adjacent
assert_kernel_only Walk.filled
assert_kernel_only Walk.three_apart

end TetraStereo.Combinatorics.Universal.Diamond
