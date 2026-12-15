import TetraStereo.Combinatorics.UniversalContactEvent
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Rational enumeration of the contact events

An eager traversal tests both parameter endpoints and both contact
bounds of each listed pair. Nonpositive bounds have their results
masked out. Division is total, with x / 0 = 0 as in the definition of
event, so a zero denominator gives 4. The caller's test must reject
out-of-band parameters. This count uses exact rational RAM operations,
without charging for their bit lengths.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime

/-- The product 4ab is shared. The rational division operation returns
zero on denominator zero. -/
def eventM (a b D : ℚ) : Meter ℚ :=
  ((unitOp (4*a)).localOp (· * b)).next fun c =>
    let offset := (unitOp (a+b)).localOp (· - D)
    let den := (offset.localOp (fun x => x*x)).localOp (c - ·)
    ((unitOp (c*D)).both den (· / ·)).localOp (4 - ·)

theorem eventM_steps (a b D : ℚ) : (eventM a b D).steps = 10 := rfl

theorem eventM_real (a b D : ℚ) : ((eventM a b D).out : ℝ) = event a b D := by
  simp only [eventM,Meter.next,Meter.both,Meter.localOp,unitOp,event,sq]
  push_cast
  rfl

variable {E : Type}

theorem candidate_rat {l H : ℚ} {a b lo hi : E → ℚ} {s : ℝ}
    (h : Candidate l H (fun i => a i) (fun i => b i) (fun i => lo i) (fun i => hi i) s) :
    ∃ r : ℚ, (r:ℝ) = s := by
  rcases h with eq | eq | ⟨i,D,bound,_,eq⟩
  · exact ⟨l,eq.symm⟩
  · exact ⟨H,eq.symm⟩
  rcases bound with rfl|rfl
  · exact ⟨_,(eventM_real (a i) (b i) (lo i)).trans eq.symm⟩
  exact ⟨_,(eventM_real (a i) (b i) (hi i)).trans eq.symm⟩

private def visitM (a b D : ℚ) (test : ℚ → Meter Bool) : Meter Bool :=
  (unitOp (decide (0 < D))).and ((eventM a b D).next test)

def sampleM (es : List E) (l H : ℚ) (a b lo hi : E → ℚ)
    (test : ℚ → Meter Bool) : Meter Bool :=
  ((test l).or (test H)).or (forAny es fun i =>
    (visitM (a i) (b i) (lo i) test).or (visitM (a i) (b i) (hi i) test))

variable (es : List E) (l H : ℚ) (a b lo hi : E → ℚ) (test : ℚ → Meter Bool)

theorem sampleM_steps {t : ℕ} (ht : ∀ s, (test s).steps = t) :
    (sampleM es l H a b lo hi test).steps = 2*t + 3 + es.length*(2*t+28) := by
  simp only [sampleM,visitM,forAny,Meter.or,Meter.and,Meter.both,Meter.next,unitOp,ht,
    eventM_steps,cells_const,loop]
  ring

theorem sampleM_iff (full : ∀ e, e ∈ es) :
    (sampleM es l H a b lo hi test).out = true ↔
      ∃ s : ℚ, Candidate l H (fun i => a i) (fun i => b i)
        (fun i => lo i) (fun i => hi i) s ∧ (test s).out = true := by
  simp only [sampleM,visitM,forAny,Meter.or,Meter.and,Meter.both,Meter.next,unitOp,
    Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((left|right)|⟨i,_,choice⟩)
    · exact ⟨l,Or.inl rfl,left⟩
    · exact ⟨H,Or.inr (Or.inl rfl),right⟩
    rcases choice with ⟨pos,ok⟩|⟨pos,ok⟩
    · exact ⟨_,Or.inr (Or.inr ⟨i,lo i,Or.inl rfl,by exact_mod_cast pos,
        eventM_real (a i) (b i) (lo i)⟩),ok⟩
    exact ⟨_,Or.inr (Or.inr ⟨i,hi i,Or.inr rfl,by exact_mod_cast pos,
      eventM_real (a i) (b i) (hi i)⟩),ok⟩
  rintro ⟨s,cand,ok⟩
  rcases cand with eq | eq | ⟨i,D,bound,pos,eq⟩
  · have h : s = l := by exact_mod_cast eq
    exact Or.inl (Or.inl (h ▸ ok))
  · have h : s = H := by exact_mod_cast eq
    exact Or.inl (Or.inr (h ▸ ok))
  refine Or.inr ⟨i,full i,?_⟩
  rcases bound with rfl|rfl
  · have e : s = (eventM (a i) (b i) (lo i)).out :=
      Rat.cast_injective (eq.trans (eventM_real (a i) (b i) (lo i)).symm)
    change (0:ℝ) < lo i at pos
    exact Or.inl ⟨by exact_mod_cast pos,e ▸ ok⟩
  have e : s = (eventM (a i) (b i) (hi i)).out :=
    Rat.cast_injective (eq.trans (eventM_real (a i) (b i) (hi i)).symm)
  change (0:ℝ) < hi i at pos
  exact Or.inr ⟨by exact_mod_cast pos,e ▸ ok⟩

assert_kernel_only eventM_real
assert_kernel_only eventM_steps
assert_kernel_only candidate_rat
assert_kernel_only sampleM_steps
assert_kernel_only sampleM_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
