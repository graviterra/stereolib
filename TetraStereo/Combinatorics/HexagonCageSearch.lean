import TetraStereo.Combinatorics.HexagonCageCover
import TetraStereo.Combinatorics.HexagonFramePin

/-!
# Exact carbon-only decision procedure on a covering component

A graph-forced bit costs no branching. For every free ring, append
the two possible choices. Both senses of a successful orbit are tested
against the requested determinants.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip

variable {I : Type} [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]

def free : List (Ring I) → ℕ
  | [] => 0
  | r :: rs => match pin G r with
    | none => free rs + 1
    | some _ => free rs

def choices : List (Ring I) → List (Ring I → Bool)
  | [] => [fun _ => false]
  | r :: rs =>
    let tail := choices rs
    let put := fun b => tail.map (fun f => Function.update f r b)
    match pin G r with
    | some b => put b
    | none => put false ++ put true

theorem choices_length (rs : List (Ring I)) :
    (choices G rs).length = 2 ^ free G rs := by
  induction rs with
  | nil => simp [choices, free]
  | cons r rs ih =>
    cases h : pin G r <;> simp [choices,free,h,ih,pow_succ,mul_two]

/- Delay tests on a tuple until its domain conditions have passed. -/
def each {A : Type} [Fintype A] {P : A → Prop} (f : ∀ x, Decidable (P x)) :
    Decidable (∀ x, P x) :=
  @Fintype.decidableForallFintype A P f _

def guarded {P Q : Prop} [Decidable P] (test : Unit → Decidable Q) : Decidable (P → Q) :=
  if hp : P then
    match test () with
    | isTrue h => isTrue (fun _ => h)
    | isFalse h => isFalse (fun k => h (k hp))
  else isTrue (fun h => (hp h).elim)

private def checkValid (hands : List (Hand I)) (b : Bool) (q : I → P) :
    Decidable (Valid G hands b q) := by
  unfold Valid Apart
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @instDecidableAnd _ _ (each fun _ => each fun _ => guarded fun _ => by infer_instance) ?_
  refine @instDecidableAnd _ _ (each fun _ => each fun _ => each fun _ =>
    guarded fun _ => guarded fun _ => guarded fun _ => by infer_instance) ?_
  refine @instDecidableAnd _ _ ?_ (by infer_instance)
  exact each fun _ => each fun _ => each fun _ => each fun _ => guarded fun _ =>
    guarded fun _ => guarded fun _ => by infer_instance

def accepts (hands : List (Hand I)) (q : I → P) : Bool :=
  letI := checkValid G hands true q
  letI := checkValid G hands false q
  decide (Valid G hands true q) || decide (Valid G hands false q)

def readBoat (q : I → P) (r : Ring I) : Bool :=
  decide (dot (q r.c-q r.x) (q r.c-q r.x) = 25/9)

def acceptsWord (t : Plan I) (hands : List (Hand I)) (bits : Ring I → Bool) : Bool :=
  let q := place t bits
  (t.rings.all fun r => bits r == readBoat q r) && accepts G hands q

def solve (t : Plan I) (hands : List (Hand I)) : Bool :=
  (choices G t.rings).any (acceptsWord G t hands)

variable {G} {hands : List (Hand I)} {p : I → V} {t : Plan I}

theorem accepts_iff (q : I → P) :
    accepts G hands q = true ↔ ∃ f : Axes, ∃ o : V, Model G hands (pose f o q) := by
  simp only [accepts,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · obtain ⟨f,hf⟩ := exists_axes true
      exact ⟨f,0,(valid_iff G f 0 hands q).mp (hf.symm ▸ h)⟩
    obtain ⟨f,hf⟩ := exists_axes false
    exact ⟨f,0,(valid_iff G f 0 hands q).mp (hf.symm ▸ h)⟩
  rintro ⟨f,o,h⟩
  have v := (valid_iff G f o hands q).mpr h
  cases hf : f.positive <;> rw [hf] at v
  · exact Or.inr v
  exact Or.inl v

theorem Cover.choice (c : Cover G t) (m : Model G hands p)
    (rs : List (Ring I)) (sub : rs ⊆ t.rings) :
    ∃ bits ∈ choices G rs, ∀ r ∈ rs, bits r = boat p r := by
  induction rs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons r rs ih =>
    obtain ⟨f,hf,h⟩ := ih (fun _ ha => sub (List.mem_cons_of_mem _ ha))
    obtain ⟨a,b,d,tet⟩ := c.local_form m r (sub (by simp))
    refine ⟨Function.update f r (boat p r),?_,?_⟩
    · rw [choices]
      cases he : pin G r with
      | some b =>
        have e := m.pin_correct c.symm tet he
        rw [e]
        exact List.mem_map_of_mem hf
      | none =>
        cases boat p r
        · exact List.mem_append_left _ (List.mem_map_of_mem hf)
        exact List.mem_append_right _ (List.mem_map_of_mem hf)
    intro v hv
    by_cases he : v = r
    · subst v; simp
    rw [Function.update_of_ne he]
    exact h v ((List.mem_cons.mp hv).resolve_left he)

/-- Stronger than mere feasibility, the candidates contain a representative
of every labelled orbit. -/
theorem Cover.enumerates (c : Cover G t) (m : Model G hands p) :
    ∃ bits ∈ choices G t.rings, ∃ f : Axes, ∃ o : V,
      p = pose f o (place t bits) ∧ Valid G hands f.positive (place t bits) := by
  obtain ⟨bits,hb,he⟩ := c.choice m t.rings (fun _ h => h)
  obtain ⟨f,o,h⟩ := c.replay m he
  exact ⟨bits,hb,f,o,h,(valid_iff G f o hands _).mpr (h ▸ m)⟩

omit [Fintype I] [DecidableEq I] in
theorem readBoat_eq (f : Axes) (o : V) (q : I → P) (r : Ring I) :
    readBoat q r = boat (pose f o q) r := by
  unfold readBoat boat
  rw [decide_eq_decide,pose_sq]
  rw [← show ((25/9:ℚ):ℝ) = 25/9 by norm_num, (Rat.cast_injective (α := ℝ)).eq_iff]

theorem word_sound {bits : Ring I → Bool} (h : acceptsWord G t hands bits = true) :
    ∃ p, Model G hands p ∧ ∀ r ∈ t.rings, bits r = boat p r := by
  simp only [acceptsWord,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,accepts_iff] at h
  obtain ⟨hb,f,o,m⟩ := h
  exact ⟨_,m,fun r hr => (hb r hr).trans (readBoat_eq f o _ r)⟩

theorem word_iff (c : Cover G t) (bits : Ring I → Bool) :
    acceptsWord G t hands bits = true ↔
      ∃ p, Model G hands p ∧ ∀ r ∈ t.rings, bits r = boat p r := by
  refine ⟨word_sound,?_⟩
  rintro ⟨p,m,h⟩
  obtain ⟨f,o,rfl⟩ := c.replay m h
  simp only [acceptsWord,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,accepts_iff]
  exact ⟨fun r hr => (h r hr).trans (readBoat_eq f o _ r).symm,f,o,m⟩

theorem solve_sound (h : solve G t hands = true) : ∃ p, Model G hands p := by
  obtain ⟨_,_,he⟩ := List.any_eq_true.mp h
  obtain ⟨p,m,_⟩ := word_sound he
  exact ⟨p,m⟩

theorem solve_iff (c : Cover G t) :
    solve G t hands = true ↔ ∃ p, Model G hands p := by
  refine ⟨solve_sound,?_⟩
  rintro ⟨p,m⟩
  obtain ⟨bits,hb,h⟩ := c.choice m t.rings (fun _ h => h)
  exact List.any_eq_true.mpr ⟨bits,hb,(word_iff c bits).mpr ⟨p,m,h⟩⟩

assert_kernel_only choices_length
assert_kernel_only Cover.enumerates
assert_kernel_only word_iff
assert_kernel_only solve_sound
assert_kernel_only solve_iff

end TetraStereo.Combinatorics.HexagonCage
