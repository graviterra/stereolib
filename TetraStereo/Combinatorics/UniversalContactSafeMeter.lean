import TetraStereo.Combinatorics.UniversalContactSafe

/-!
# Linear decision with supplied injective endpoints

The contact test and the injective fan test share a table of signed
volumes at each endpoint. The list here contains every tip exactly
once because the second test counts ties at the largest parameter.
The caller supplies endpoint injectivity. The remaining geometric
conditions on the endpoints are checked by the meter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonStrip HexagonCage.Runtime

variable {J E : Type}

def safeSignM (D : Data J E) (a b : J → ℚ) : Meter Bool :=
  (D.signM a b).and (uniqueM D.xs D.l D.L D.k a b)

theorem safeSignM_steps (D : Data J E) (a b : J → ℚ) :
    (D.safeSignM a b).steps = 31*D.xs.length + 36*D.es.length + 38 := by
  simp only [safeSignM,Meter.and,Meter.both,signM_steps,uniqueM_steps]
  omega

theorem safeSignM_iff {D : Data J E} {a b : J → ℚ} {p q : (Fin 3 ⊕ J) → V}
    (h : D.Listed) (nd : D.xs.Nodup) (v : D.Valid)
    (hp : p ∈ D.region) (hq : q ∈ D.region) (ip : Function.Injective p) (iq : Function.Injective q)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (D.safeSignM a b).out = true ↔ JoinedIn D.safeRegion p q := by
  rw [safe_iff h v]
  simp only [safeSignM,Meter.and,Meter.both,Bool.and_eq_true,signM_iff h v hp hq ha hb]
  exact and_congr_right fun _ => uniqueM_correct h.1 h.2 nd v.1 v.2 hp.1 hq.1 ip iq ha hb

variable {n : ℕ} (D : Data (Fin n) E) (p q : QSites (Fin n))

def safePathM : Meter (Option Bool) :=
  let ok := D.guardM.and ((D.checkEndpoint p).and (D.checkEndpoint q))
  let solve := (volumesM p).next fun a => (volumesM q).next fun b => D.safeSignM a.get b.get
  ok.both solve fun good pass => if good then some pass else none

theorem safePathM_steps :
    (D.safePathM p q).steps = 93*D.xs.length + 72*n + 62*D.es.length + 120 := by
  simp only [safePathM,Meter.and,Meter.both,Meter.next,guardM_steps,checkEndpoint,
    endpointM_steps,volumesM_steps,safeSignM_steps]
  omega

variable {D p q}

theorem safePathM_none (h : D.Listed) :
    (D.safePathM p q).out = none ↔
      ¬ (D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region) := by
  simp only [safePathM,Meter.and,Meter.both,checkEndpoint,ite_eq_right_iff,
    Bool.and_eq_true,guardM_iff h,endpointM_iff h.1 h.2,reduceCtorEq,imp_false]
  rfl

theorem safePathM_true (h : D.Listed) (nd : D.xs.Nodup)
    (ip : Function.Injective (realSites p)) (iq : Function.Injective (realSites q)) :
    (D.safePathM p q).out = some true ↔
      D.Valid ∧ JoinedIn D.safeRegion (realSites p) (realSites q) := by
  by_cases good : D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region
  · obtain ⟨v,hp,hq⟩ := good
    have g := (guardM_iff h).mpr v
    have a : (D.checkEndpoint p).out = true := (endpointM_iff h.1 h.2).mpr hp
    have b : (D.checkEndpoint q).out = true := (endpointM_iff h.1 h.2).mpr hq
    simp only [safePathM,Meter.and,Meter.both,Meter.next,g,a,b,Bool.true_and,
      ↓reduceIte,Option.some.injEq,and_iff_right v]
    exact safeSignM_iff h nd v hp hq ip iq (volumesM_signed p) (volumesM_signed q)
  rw [(safePathM_none h).mpr good]
  exact iff_of_false (by decide) fun hv =>
    good ⟨hv.1,hv.2.source_mem.1,hv.2.target_mem.1⟩

theorem safePathM_false (h : D.Listed) (nd : D.xs.Nodup)
    (ip : Function.Injective (realSites p)) (iq : Function.Injective (realSites q)) :
    (D.safePathM p q).out = some false ↔
      (D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region) ∧
      ¬ JoinedIn D.safeRegion (realSites p) (realSites q) := by
  have yes := safePathM_true h nd ip iq
  have bad := safePathM_none (p := p) (q := q) h
  cases e : (D.safePathM p q).out with
  | none => grind
  | some x => cases x <;> grind

assert_kernel_only safeSignM_steps
assert_kernel_only safeSignM_iff
assert_kernel_only safePathM_steps
assert_kernel_only safePathM_none
assert_kernel_only safePathM_true
assert_kernel_only safePathM_false

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
