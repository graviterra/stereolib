import TetraStereo.Combinatorics.UniversalContactPath
import TetraStereo.Combinatorics.UniversalFlipRuntime

/-!
# Checking rational Cartesian data for a fan with contacts

The three common edges are checked once. Each tip contributes three
fixed squared distances. Each listed contact contributes one closed
band test. The input list must visit every tip and be nonempty, but
repetitions do not affect correctness. Positivity of the model fields
is needed for motion theorems, independently of endpoint validation.

As in the other arithmetic meters, input fields are directly indexed.
The cost includes the full traversals even when an early check fails.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

variable {J E : Type}

abbrev QSites (J : Type) := (Fin 3 ⊕ J) → QVec

private noncomputable def site (u : QVec) : V := WithLp.toLp 2 fun k => (u k : ℝ)

noncomputable def realSites (p : QSites J) : (Fin 3 ⊕ J) → V := fun t => site (p t)

private def gapSqM (u v : QVec) : Meter ℚ :=
  let term := fun i => (unitOp (u i - v i)).localOp fun x => x*x
  ((term 0).both (term 1) (· + ·)).both (term 2) (· + ·)

private theorem gapSqM_real (u v : QVec) :
    ((gapSqM u v).out : ℝ) = ‖site u - site v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [site,Fin.sum_univ_succ,gapSqM,Meter.localOp,Meter.both,unitOp]
  ring

private def fixedM (u v : QVec) (k : ℚ) : Meter Bool :=
  (gapSqM u v).localOp fun d => decide (d = k)

private def betweenM (u v : QVec) (l L : ℚ) : Meter Bool :=
  (gapSqM u v).next fun d => (unitOp (decide (l ≤ d))).and (unitOp (decide (d ≤ L)))

private theorem fixedM_iff (u v : QVec) (k : ℚ) :
    (fixedM u v k).out = true ↔ ‖site u - site v‖^2 = (k:ℝ) := by
  rw [← gapSqM_real]
  simp [fixedM,Meter.localOp]

private theorem betweenM_iff (u v : QVec) (l L : ℚ) :
    (betweenM u v l L).out = true ↔ ‖site u - site v‖^2 ∈ Set.Icc (l:ℝ) (L:ℝ) := by
  rw [← gapSqM_real]
  simp [betweenM,Meter.next,Meter.and,Meter.both,unitOp,Set.mem_Icc]

def endpointM (xs : List J) (l L : ℚ) (k : J → ℚ)
    (es : List E) (i j : E → J) (lo hi : E → ℚ) (p : QSites J) : Meter Bool :=
  let face := (betweenM (p (.inl 0)) (p (.inl 1)) l L).and
    ((fixedM (p (.inl 0)) (p (.inl 2)) 1).and (fixedM (p (.inl 1)) (p (.inl 2)) 1))
  let tips := forAll xs fun t =>
    (fixedM (p (.inl 0)) (p (.inr t)) 1).and
      ((fixedM (p (.inl 1)) (p (.inr t)) 1).and (fixedM (p (.inl 2)) (p (.inr t)) (k t)))
  let pairs := forAll es fun e => betweenM (p (.inr (i e))) (p (.inr (j e))) (lo e) (hi e)
  face.and (tips.and pairs)

theorem endpointM_steps (xs : List J) (l L : ℚ) (k : J → ℚ)
    (es : List E) (i j : E → J) (lo hi : E → ℚ) (p : QSites J) :
    (endpointM xs l L k es i j lo hi p).steps = 30 * xs.length + 13 * es.length + 36 := by
  simp only [endpointM,forAll,Meter.and,Meter.both,betweenM,fixedM,gapSqM,Meter.next,
    Meter.localOp,unitOp,cells_const,loop]
  omega

theorem endpointM_iff {xs : List J} {l L : ℚ} {k : J → ℚ}
    {es : List E} {i j : E → J} {lo hi : E → ℚ} {p : QSites J}
    (ne : xs ≠ []) (full : ∀ t, t ∈ xs) :
    (endpointM xs l L k es i j lo hi p).out = true ↔
      realSites p ∈ System (l:ℝ) L (fun t => (k t:ℝ))
        (Contacts es i j (fun e => (lo e:ℝ)) (fun e => (hi e:ℝ))) := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil xs ne
  simp only [endpointM,forAll,List.all_eq_true,Meter.and,Meter.both,Bool.and_eq_true,
    fixedM_iff,betweenM_iff,Rat.cast_one]
  constructor
  · rintro ⟨⟨ab,ac,bc⟩,tip,pairs⟩
    exact ⟨⟨_,ab,fun t => ⟨rfl,ac,bc,tip t (full t)⟩⟩,pairs⟩
  rintro ⟨⟨s,hs,fit⟩,pairs⟩
  obtain ⟨ab,ac,bc,_⟩ := fit x
  subst s
  exact ⟨⟨hs,ac,bc⟩,fun t _ => (fit t).2.2.2,pairs⟩

def volumeM (p : QSites J) (t : J) : Meter ℚ := orientM (p ∘ cell t)

theorem volumeM_steps (p : QSites J) (t : J) : (volumeM p t).steps = 35 :=
  orientM_steps _

theorem volumeM_real (p : QSites J) (t : J) :
    ((volumeM p t).out : ℝ) = orient (realSites p ∘ cell t) :=
  orientM_real (p ∘ cell t)

theorem volumeM_signed (p : QSites J) (t : J) :
    Signed (volumeM p t).out (orient (realSites p ∘ cell t)) := by
  rw [← volumeM_real]
  simp [Signed]

variable {n : ℕ}

/-- Tabulate an array of n values. The control cost is one step per
emitted cell and one for termination, as for the list meter `emit`. -/
def tabulateM {α : Type} (f : Fin n → Meter α) : Meter (Vector α n) :=
  ⟨Vector.ofFn (fun t => (f t).out),cells (List.finRange n) (fun t => (f t).steps)⟩

theorem tabulateM_get {α : Type} (f : Fin n → Meter α) (t : Fin n) :
    (tabulateM f).out.get t = (f t).out :=
  Vector.getElem_ofFn (f := fun i => (f i).out) t.isLt

/-- Each signed volume is stored once, even when several contacts
refer to the same tip. Zero is stored exactly at a flat tip. -/
def volumesM (p : QSites (Fin n)) : Meter (Vector ℚ n) := tabulateM (volumeM p)

theorem volumesM_steps (p : QSites (Fin n)) : (volumesM p).steps = 36 * n + 1 := by
  simp only [volumesM,tabulateM,volumeM_steps,cells_const,loop,List.length_finRange]
  omega

theorem volumesM_get (p : QSites (Fin n)) (t : Fin n) :
    (volumesM p).out.get t = (volumeM p t).out := tabulateM_get _ _

theorem volumesM_signed (p : QSites (Fin n)) (t : Fin n) :
    Signed ((volumesM p).out.get t) (orient (realSites p ∘ cell t)) := by
  rw [volumesM_get]
  exact volumeM_signed p t

assert_kernel_only endpointM_steps
assert_kernel_only endpointM_iff
assert_kernel_only volumeM_steps
assert_kernel_only volumeM_real
assert_kernel_only volumeM_signed
assert_kernel_only tabulateM_get
assert_kernel_only volumesM_steps
assert_kernel_only volumesM_get
assert_kernel_only volumesM_signed

end TetraStereo.Combinatorics.Universal.Flip.Fan
