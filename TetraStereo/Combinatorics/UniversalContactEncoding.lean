import TetraStereo.Combinatorics.UniversalContactEncodingBands
import TetraStereo.Combinatorics.UniversalContactChart
import TetraStereo.Combinatorics.UniversalContactParityCycle

/-!
# Arbitrary signed graphs as independent contact constraints

Use a distinct rational tip parameter in [3/4,1] for each vertex.
Every prescribed sign assignment is geometrically realizable before
adding the contacts, at every shared squared length in [1,2]. The
same two bands suffice on every edge, with one chosen by its label.
No contact can change the sign requirement by varying the shared
length inside this interval.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding

open Set HexagonStrip

variable {J E : Type}

/-- The bit on an edge says whether its endpoint signs must agree. -/
def Satisfies (es : List E) (i j : E → J) (required : E → Bool) (b : J → Bool) :=
  ∀ e ∈ es, (b (i e) == b (j e)) = required e

noncomputable def system (k : J → ℚ) (es : List E) (i j : E → J) (required : E → Bool) :=
  System 1 2 (fun x => (k x : ℝ))
    (Contacts es i j (fun e => lo (required e)) (fun e => hi (required e)))

variable {k : J → ℚ} {es : List E} {i j : E → J} {required : E → Bool}
  {p q : (Fin 3 ⊕ J) → V} {b c : J → Bool} {s : ℝ}

theorem Labels.strict (code : Labels k) (hs : s ∈ Icc (1:ℝ) 2) (x : J) :
    s < 4-(k x : ℝ) := by
  linarith only [hs.2,(code.real x).2]

theorem Labels.realize (code : Labels k) (hs : s ∈ Icc (1:ℝ) 2) (b : J → Bool) :
    ∃ p, AtBase (fun x => (k x : ℝ)) s p ∧ Marks b p := by
  obtain ⟨p,h⟩ := exists_marked_fan (fun x => (k x : ℝ)) s (zero_lt_one.trans_le hs.1)
    (hs.2.trans_lt (by norm_num)) code.pos (fun x => (code.strict hs x).le) b
  exact ⟨p,fun x => (h x).1,fun x => (h x).2⟩

theorem Labels.marked_iff (code : Labels k) (hs : s ∈ Icc (1:ℝ) 2)
    (base : AtBase (fun x => (k x : ℝ)) s p) (mark : Marks b p) :
    p ∈ system k es i j required ↔ Satisfies es i j required b := by
  have model : Model 1 2 (fun x => (k x : ℝ)) p := ⟨s,hs,base⟩
  unfold system System
  rw [mem_setOf_eq,and_iff_right model,← mark.bands base (zero_lt_one.trans_le hs.1)
    hs.2 (by norm_num)]
  exact forall_congr' fun e => forall_congr' fun _ =>
    band_iff (code.real (i e)) (code.real (j e)) hs _ _

theorem Labels.sound (code : Labels k) (hp : p ∈ system k es i j required)
    (mark : Marks b p) : Satisfies es i j required b := by
  obtain ⟨s,hs,base⟩ := hp.1
  exact (code.marked_iff hs base mark).mp hp

/-- A satisfying assignment can be realized at every shared squared
length in [1,2]. No independent choices of local coordinates are used. -/
theorem Labels.at_iff (code : Labels k) (hs : s ∈ Icc (1:ℝ) 2) :
    (∃ p ∈ system k es i j required,
      AtBase (fun x => (k x : ℝ)) s p ∧ Marks b p) ↔ Satisfies es i j required b := by
  constructor
  · rintro ⟨p,hp,_,mark⟩
    exact code.sound hp mark
  intro sat
  obtain ⟨p,base,mark⟩ := code.realize hs b
  exact ⟨p,(code.marked_iff hs base mark).mpr sat,base,mark⟩

theorem Labels.nonempty_iff (code : Labels k) :
    (system k es i j required).Nonempty ↔ ∃ b, Satisfies es i j required b := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨b,mark⟩ := marks_exist p
    exact ⟨b,code.sound hp mark⟩
  rintro ⟨b,sat⟩
  obtain ⟨p,hp,_⟩ := (code.at_iff (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)).mpr sat
  exact ⟨p,hp⟩

theorem Labels.walk_iff (code : Labels k) :
    (system k es i j required).Nonempty ↔
      ∀ x, ¬ ParityWalk es i j (fun e same => same == required e) x x true := by
  rw [code.nonempty_iff,← parity_walk_iff]
  simp only [Satisfies,beq_iff_eq]

theorem Labels.injective [Nonempty J] (code : Labels k) (hp : p ∈ system k es i j required) :
    Function.Injective p := by
  apply (hp.1.injective_iff zero_lt_one code.pos).mpr
  exact fun x y ne eq => (ne (code.distinct (Rat.cast_injective eq))).elim

theorem Labels.nonzero (code : Labels k) (hp : p ∈ system k es i j required) (x : J) :
    orient (p ∘ cell x) ≠ 0 := by
  obtain ⟨s,hs,fit⟩ := hp.1
  exact mt ((fit x).flat_iff (zero_lt_one.trans_le hs.1) (code.pos x)).mp
    (code.strict hs x).ne

private theorem oriented {u v : ℝ} {r t : Bool}
    (a : Marked r u) (b : Marked t v) (nu : u ≠ 0) (nv : v ≠ 0)
    (nonneg : 0 ≤ u*v) : r = t := by
  cases r <;> cases t <;> simp only [Marked,Bool.false_eq_true,↓reduceIte] at a b
  · rfl
  · exact (nonneg.not_gt (mul_neg_of_neg_of_pos (lt_of_le_of_ne a nu)
      (lt_of_le_of_ne b nv.symm))).elim
  · exact (nonneg.not_gt (mul_neg_of_pos_of_neg (lt_of_le_of_ne a nu.symm)
      (lt_of_le_of_ne b nv))).elim
  rfl

/-- On a finite nonempty graph, the satisfying bit assignments are
exactly the path components of the labelled realization space. -/
theorem Labels.joined_iff [Finite J] [Nonempty J] (code : Labels k)
    (hp : p ∈ system k es i j required) (hq : q ∈ system k es i j required)
    (mp : Marks b p) (mq : Marks c q) :
    JoinedIn (system k es i j required) p q ↔ b = c := by
  constructor
  · intro path
    funext x
    apply oriented (mp x) (mq x) (code.nonzero hp x) (code.nonzero hq x)
    by_contra! opp
    obtain ⟨z,hz,flat⟩ := Tree.must_zero path (cell x) opp
    exact code.nonzero hz x flat
  rintro rfl
  exact (mp.compatible mq).join zero_lt_one code.pos (contacts_screen _ _ _ _ _) hp hq

assert_kernel_only Labels.realize
assert_kernel_only Labels.marked_iff
assert_kernel_only Labels.at_iff
assert_kernel_only Labels.nonempty_iff
assert_kernel_only Labels.walk_iff
assert_kernel_only Labels.injective
assert_kernel_only Labels.nonzero
assert_kernel_only Labels.joined_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding
