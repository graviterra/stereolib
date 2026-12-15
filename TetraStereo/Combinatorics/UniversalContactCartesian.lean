import TetraStereo.Combinatorics.UniversalContactRun
import TetraStereo.Combinatorics.UniversalContactEndpoint

/-!
# End-to-end decision for a pair of rational Cartesian poses

The tip list covers the typed labels. No hypothesis about the values
of the coordinates, bands, volume codes or positivity is needed.
The result distinguishes invalid inputs from disconnected valid poses.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonCage.Runtime
variable {n : ℕ} {E : Type} (D : Data (Fin n) E) (p q : QSites (Fin n))

def checkEndpoint (p : QSites (Fin n)) :=
  endpointM D.xs D.l D.L D.k D.es D.i D.j D.lo D.hi p

def pathM : Meter (Option Bool) :=
  let ok := D.guardM.and ((D.checkEndpoint p).and (D.checkEndpoint q))
  let solve := (volumesM p).next fun a => (volumesM q).next fun b => D.signM a.get b.get
  ok.both solve fun good pass => if good then some pass else none

theorem pathM_steps :
    (D.pathM p q).steps = 77*D.xs.length + 72*n + 62*D.es.length + 103 := by
  simp only [pathM,Meter.and,Meter.both,Meter.next,guardM_steps,checkEndpoint,endpointM_steps,
    volumesM_steps,signM_steps]
  omega

variable {D p q}

theorem pathM_none (h : D.Listed) :
    (D.pathM p q).out = none ↔
      ¬ (D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region) := by
  simp only [pathM,Meter.and,Meter.both,checkEndpoint,ite_eq_right_iff,
    Bool.and_eq_true,guardM_iff h,endpointM_iff h.1 h.2,reduceCtorEq,imp_false]
  rfl

theorem pathM_true (h : D.Listed) :
    (D.pathM p q).out = some true ↔
      D.Valid ∧ JoinedIn D.region (realSites p) (realSites q) := by
  by_cases good : D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region
  · obtain ⟨v,hp,hq⟩ := good
    have g := (guardM_iff h).mpr v
    have a : (D.checkEndpoint p).out = true := (endpointM_iff h.1 h.2).mpr hp
    have b : (D.checkEndpoint q).out = true := (endpointM_iff h.1 h.2).mpr hq
    simp only [pathM,Meter.and,Meter.both,Meter.next,g,a,b,Bool.true_and,
      ↓reduceIte,Option.some.injEq,and_iff_right v]
    exact signM_iff h v hp hq (volumesM_signed p) (volumesM_signed q)
  rw [(pathM_none h).mpr good]
  exact iff_of_false (by decide) fun hv => good ⟨hv.1,hv.2.mem⟩

theorem pathM_false (h : D.Listed) :
    (D.pathM p q).out = some false ↔
      (D.Valid ∧ realSites p ∈ D.region ∧ realSites q ∈ D.region) ∧
      ¬ JoinedIn D.region (realSites p) (realSites q) := by
  have yes := pathM_true (p := p) (q := q) h
  have bad := pathM_none (p := p) (q := q) h
  cases e : (D.pathM p q).out with
  | none => grind
  | some x => cases x <;> grind

assert_kernel_only pathM_steps
assert_kernel_only pathM_none
assert_kernel_only pathM_true
assert_kernel_only pathM_false
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
