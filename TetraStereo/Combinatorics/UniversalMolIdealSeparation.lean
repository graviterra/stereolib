import TetraStereo.Combinatorics.UniversalMolIdealWalk

/-!
# Directional certificates of nonclosure

A unit normal covering all incoming single directions in a cap of
half-angle 60° has strictly positive projection on every complete step
when s > d > 0. It can also separate a residual chain after cancelling
the Z contribution. The argument allows arbitrary rotations at singles.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {s d : ℝ} {a b c t u v : V}

theorem Turn.symm (h : Turn a b) : Turn b a :=
  ⟨h.2.1,h.1,by rw [real_inner_comm,h.2.2]⟩

theorem Turn.plus (h : Turn a b) : UnitDir (a+b) := by
  rcases h with ⟨ha,hb,e⟩
  unfold UnitDir at *
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm a b]
  linarith

theorem Turn.left (h : Turn a b) : ⟪a+b,a⟫_ℝ = 1/2 := by
  rw [inner_add_left,real_inner_comm a b,h.2.2]
  linarith [show ⟪a,a⟫_ℝ = 1 from h.1]

theorem Turn.right (h : Turn a b) : ⟪a+b,b⟫_ℝ = 1/2 := by
  rw [add_comm]
  exact h.symm.left

theorem triangle (ab : Turn a b) (bc : Turn b c) (ca : Turn c a) :
    a + (b+c) = 0 := by
  have h := bc.plus
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have sum : ⟪b+c,a+(b+c)⟫_ℝ = ⟪b+c,a⟫_ℝ + ⟪b+c,b+c⟫_ℝ := inner_add_right ..
  rw [inner_add_left,sum,real_inner_comm a (b+c),inner_add_right,inner_add_right]
  linarith [ab.2.2,ca.symm.2.2,show ⟪a,a⟫_ℝ = 1 from ab.1,
    show ⟪b+c,b+c⟫_ℝ = 1 from h]

theorem cap (ht : UnitDir t) (hu : UnitDir u) (hv : UnitDir v)
    (huv : ⟪u,v⟫_ℝ = 1/2) (htu : 1/2 ≤ ⟪t,u⟫_ℝ) : -(1/2) ≤ ⟪t,v⟫_ℝ := by
  have H : 0 ≤ ⟪t+v-u,t+v-u⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_comm t v,real_inner_comm t u,real_inner_comm u v] at H
  unfold UnitDir at *
  linarith

theorem forward (hd : 0 < d) (hs : d < s) (ht : UnitDir t)
    (hu : UnitDir u) (hv : UnitDir v) (huv : ⟪u,v⟫_ℝ = 1/2)
    (htu : 1/2 ≤ ⟪t,u⟫_ℝ) : 0 < ⟪t,step s d u v⟫_ℝ := by
  rw [step,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (cap ht hu hv huv htu) hd.le,
    mul_le_mul_of_nonneg_left htu (hd.trans hs).le]

theorem extra_cap (hd : 0 < d) (hs : d < s) (ht : UnitDir t)
    {es : List (V × V)} (h : ∀ p ∈ es, Straight p ∧ 1/2 ≤ ⟪t,p.1⟫_ℝ) :
    0 ≤ ⟪t,extra s d es⟫_ℝ ∧ (es ≠ [] → 0 < ⟪t,extra s d es⟫_ℝ) := by
  induction es with
  | nil => simp [extra]
  | cons p ps ih =>
    obtain ⟨⟨⟨a,b,c⟩,f⟩,g⟩ := List.forall_mem_cons.mp h
    have pos := add_pos_of_pos_of_nonneg (forward hd hs ht a b c f) (ih g).1
    have e : extra s d (p::ps) = step s d p.1 p.2 + extra s d ps := by simp [extra]
    rw [e,inner_add_right]
    exact ⟨pos.le,fun _ => pos⟩

theorem zero_extra (hd : 0 < d) (hs : d < s) (ht : UnitDir t)
    {es : List (V × V)} (h : ∀ p ∈ es, Straight p ∧ 1/2 ≤ ⟪t,p.1⟫_ℝ)
    (eq : extra s d es = 0) : es = [] := by
  by_contra ne
  have pos := (extra_cap hd hs ht h).2 ne
  rw [eq,inner_zero_right] at pos
  exact lt_irrefl _ pos

theorem no_zero {es : List (V × V)} (hd : 0 < d) (hs : d < s) (pos : 0 < es.length)
    (h : ∀ p ∈ es, Straight p ∧ p.1 = a) (eq : extra s d es = 0) : False := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil es (List.ne_nil_of_length_pos pos)
  have ha : UnitDir a := (h p hp).2 ▸ (h p hp).1.1
  apply List.ne_nil_of_length_pos pos
  apply zero_extra hd hs ha _ eq
  intro q hq
  exact ⟨(h q hq).1,by rw [(h q hq).2]; linarith [show ⟪a,a⟫_ℝ = 1 from ha]⟩

theorem no_two {es : List (V × V)} (hd : 0 < d) (hs : d < s) (ab : Turn a b)
    (h : ∀ p ∈ es, Straight p ∧ (p.1 = a ∨ p.1 = b))
    (eq : (s+2*d) • (a+b) + extra s d es = 0) : False := by
  have q := (extra_cap hd hs ab.plus (es := es) fun p hp => by
    refine ⟨(h p hp).1,?_⟩
    rcases (h p hp).2 with e|e
    · rw [e,ab.left]
    · rw [e,ab.right]).1
  have r := congrArg (fun x => ⟪a+b,x⟫_ℝ) eq
  dsimp only at r
  rw [inner_add_right,real_inner_smul_right,show ⟪a+b,a+b⟫_ℝ = 1 from ab.plus,
    inner_zero_right] at r
  linarith

/-- Three corners form a triangle. A nonempty E part must visit every one
of those directions, regardless of how long the word is. -/
theorem triangle_visits {es : List (V × V)} (hd : 0 < d) (hs : d < s)
    (bc : Turn b c) (h : ∀ p ∈ es, Straight p ∧ (p.1 = a ∨ p.1 = b ∨ p.1 = c))
    (eq : extra s d es = 0) (ne : es ≠ []) : a ∈ es.map Prod.fst := by
  by_contra missing
  apply ne
  apply zero_extra hd hs bc.plus _ eq
  intro p hp
  refine ⟨(h p hp).1,?_⟩
  rcases (h p hp).2 with e|e|e
  · exact False.elim (missing (List.mem_map.mpr ⟨p,hp,e⟩))
  · rw [e,bc.left]
  · rw [e,bc.right]

theorem Turn.ne (ab : Turn a b) : a ≠ b := by
  rintro rfl
  linarith [show ⟪a,a⟫_ℝ = 1 from ab.1,ab.2.2]

theorem three {es : List (V × V)} (hd : 0 < d) (hs : d < s)
    (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (h : ∀ p ∈ es, Straight p ∧ (p.1 = a ∨ p.1 = b ∨ p.1 = c))
    (eq : extra s d es = 0) (ne : es ≠ []) : 3 ≤ es.length := by
  classical
  have one := triangle_visits hd hs bc h eq ne
  have two := triangle_visits (a := b) hd hs ca (by grind) eq ne
  have th := triangle_visits (a := c) hd hs ab (by grind) eq ne
  have sub : ({a,b,c} : Finset V) ⊆ (es.map Prod.fst).toFinset := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rw [List.mem_toFinset]
    rcases hv with rfl|rfl|rfl <;> assumption
  have size := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simpa [ab.ne,bc.ne,ca.ne.symm] using size

assert_kernel_only Turn.symm
assert_kernel_only Turn.plus
assert_kernel_only Turn.left
assert_kernel_only Turn.right
assert_kernel_only triangle
assert_kernel_only cap
assert_kernel_only forward
assert_kernel_only extra_cap
assert_kernel_only zero_extra
assert_kernel_only no_zero
assert_kernel_only no_two
assert_kernel_only triangle_visits
assert_kernel_only Turn.ne
assert_kernel_only three
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
