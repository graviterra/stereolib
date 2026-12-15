import TetraStereo.Combinatorics.UniversalGaugeLogicDecode

/-!
# Joint pinning and forced changes

A user may require several literals at once. The only new obstructions
are paths from a required literal to the complement of a required
literal, possibly the same one. No new closure is necessary.

A repair of any old model flips precisely those old choices that
every pinned model has to change. For the row decoder this repair is
equivalent to prefixing the column order with the complements of the
required literals. Repetitions in the pin list are allowed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

open Relation

variable {I : Type} {E : Lit I → Lit I → Prop} {R : Lit I → Lit I → Bool}
  {ls ps : List (Lit I)} {x y : I → Bool} {u v : Lit I}

def Pins (x : I → Bool) (ps : List (Lit I)) := ∀ u ∈ ps, Chosen x u

def Compatible (E : Lit I → Lit I → Prop) (ps : List (Lit I)) :=
  ∀ u ∈ ps, ∀ v ∈ ps, ¬ ReflTransGen E u (opp v)

def blocked (R : Lit I → Lit I → Bool) (ps : List (Lit I)) (u : Lit I) :=
  ps.any fun v => R u (opp v)

def isCompatible (R : Lit I → Lit I → Bool) (ps : List (Lit I)) :=
  ps.all fun u => !(blocked R ps u)

def repair (R : Lit I → Lit I → Bool) (ps : List (Lit I)) (x : I → Bool) (i : I) :=
  if blocked R ps (i,true) then false else blocked R ps (i,false) || x i

def decodePins (R : Lit I → Lit I → Bool) (ls ps : List (Lit I)) :=
  decode R (ps.map opp ++ ls)

theorem blocked_iff (ok : Exact E R) : blocked R ps u = true ↔
    ∃ v ∈ ps, ReflTransGen E u (opp v) := by
  simp only [blocked,List.any_eq_true,ok u]

theorem isCompatible_iff (ok : Exact E R) : isCompatible R ps = true ↔ Compatible E ps := by
  simp only [isCompatible,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    blocked_iff ok,not_exists,not_and,Compatible]

theorem Models.avoid (h : Models E x) (ok : Exact E R) (pin : Pins x ps)
    (sel : Chosen x u) : blocked R ps u = false := by
  cases bad : blocked R ps u
  · rfl
  obtain ⟨v,mem,path⟩ := (blocked_iff ok).mp bad
  exact ((chosen_opp x v).mp (h.reach _ _ path sel) (pin v mem)).elim

theorem Models.compatible (h : Models E x) (pin : Pins x ps) : Compatible E ps :=
  fun u hu v hv path => (chosen_opp x v).mp (h.reach _ _ path (pin u hu)) (pin v hv)

private theorem one_free (dual : Dual E) (ok : Exact E R) (good : Compatible E ps)
    (u : Lit I) : blocked R ps u = true → blocked R ps (opp u) = false := by
  intro hit
  cases other : blocked R ps (opp u)
  · rfl
  obtain ⟨v,mem,path⟩ := (blocked_iff ok).mp hit
  obtain ⟨w,hw,back⟩ := (blocked_iff ok).mp other
  have f := dual.reach _ _ back
  rw [opp_opp,opp_opp] at f
  exact (good w hw v mem (f.trans path)).elim

private theorem through (ok : Exact E R) (edge : E u v) (hit : blocked R ps v = true) :
    blocked R ps u = true := by
  obtain ⟨w,hw,path⟩ := (blocked_iff ok).mp hit
  exact (blocked_iff ok).mpr ⟨w,hw,.head edge path⟩

theorem repair_iff (dual : Dual E) (ok : Exact E R) (good : Compatible E ps) :
    Chosen (repair R ps x) u ↔
      blocked R ps u = false ∧ (blocked R ps (opp u) = true ∨ Chosen x u) := by
  have legal := one_free dual ok good u
  rcases u with ⟨i,_|_⟩
  · simp only [Chosen,opp,repair,Bool.not_false] at legal ⊢
    cases a : blocked R ps (i,true) <;> cases b : blocked R ps (i,false) <;>
      cases x i <;> simp_all
  simp only [Chosen,opp,repair,Bool.not_true] at legal ⊢
  cases a : blocked R ps (i,true) <;> cases b : blocked R ps (i,false) <;> simp

theorem repair_models (dual : Dual E) (ok : Exact E R) (good : Compatible E ps)
    (h : Models E x) : Models E (repair R ps x) ∧ Pins (repair R ps x) ps := by
  constructor
  · intro u v edge sel
    obtain ⟨free,reason⟩ := (repair_iff dual ok good).mp sel
    apply (repair_iff dual ok good).mpr
    constructor
    · cases hit : blocked R ps v
      · rfl
      exact (Bool.false_ne_true (free.symm.trans (through ok edge hit))).elim
    exact reason.imp (through ok (dual _ _ edge)) (h _ _ edge)
  intro u mem
  have hit : blocked R ps (opp u) = true := (blocked_iff ok).mpr ⟨u,mem,.refl⟩
  have free := one_free dual ok good (opp u) hit
  rw [opp_opp] at free
  exact (repair_iff dual ok good).mpr ⟨free,.inl hit⟩

/-- Every changed coordinate is changed in every pinned solution. -/
theorem repair_minimal (ok : Exact E R) (h : Models E y) (pin : Pins y ps)
    (i : I) (moved : repair R ps x i ≠ x i) : y i ≠ x i := by
  intro eq
  have safe := h.avoid ok pin (u := (i,x i)) eq
  apply moved
  unfold repair
  cases old : x i <;> rw [old] at safe <;> simp [safe]

theorem pins_iff (dual : Dual E) :
    (∃ x, Models E x ∧ Pins x ps) ↔ Clear E ∧ Compatible E ps := by
  refine ⟨fun ⟨_,h,pin⟩ => ⟨h.clear,h.compatible pin⟩,?_⟩
  rintro ⟨clean,good⟩
  obtain ⟨x,h⟩ := (models_iff dual).mpr clean
  classical
  let R (u v : Lit I) := decide (ReflTransGen E u v)
  have ok : Exact E R := fun _ _ => decide_eq_true_iff
  exact ⟨_,repair_models dual ok good h⟩

private theorem scan_step : ∀ c d s t k r : Bool,
    ((c || s) = true → (d || t) = false) →
    ((s = true → t = false) → r = if s then false else t || k) →
    (if c = d then r else d) = if c || s then false else (d || t) || k := by
  decide +kernel

private theorem scan (a b : Lit I → Bool) (ps ls : List (Lit I))
    (free : ps.any (fun v => a (opp v)) = true → ps.any (fun v => b (opp v)) = false) :
    (rowMeter a b (ps.map opp ++ ls)).1 =
      (if ps.any (fun v => a (opp v)) then false else
        ps.any (fun v => b (opp v)) || (rowMeter a b ls).1) := by
  induction ps with
  | nil => simp
  | cons v ps ih =>
    simp only [List.any_cons,List.map_cons,List.cons_append] at free ⊢
    have first (j : Lit I) (js : List (Lit I)) : (rowMeter a b (j::js)).1 =
        if a j = b j then (rowMeter a b js).1 else b j := by
      rw [rowMeter]
      split <;> rfl
    rw [first]
    exact scan_step _ _ _ _ _ _ free ih

theorem decodePins_eq (dual : Dual E) (ok : Exact E R) (good : Compatible E ps) :
    decodePins R ls ps = repair R ps (decode R ls) := by
  funext i
  exact scan (R (i,true)) (R (i,false)) ps ls (one_free dual ok good (i,true))

theorem decodePins_models (dual : Dual E) (ok : Exact E R) (cover : ∀ u, u ∈ ls)
    (clean : Clear E) (good : Compatible E ps) :
    Models E (decodePins R ls ps) ∧ Pins (decodePins R ls ps) ps := by
  rw [decodePins_eq dual ok good]
  exact repair_models dual ok good (decode_models dual ok cover clean)

assert_kernel_only isCompatible_iff
assert_kernel_only repair_iff
assert_kernel_only repair_models
assert_kernel_only repair_minimal
assert_kernel_only pins_iff
assert_kernel_only decodePins_eq
assert_kernel_only decodePins_models
end TetraStereo.Combinatorics.UniversalStereo.Gauge
