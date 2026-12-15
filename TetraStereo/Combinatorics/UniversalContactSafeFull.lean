import TetraStereo.Combinatorics.UniversalContactSafeInput

/-!
# End-to-end injective motion from typed Cartesian data

Generate the full list of n indices once and share it between the
endpoint checks and the path test. The auxiliary list in the input
record is ignored. An empty tip type, a failed positivity guard or a
failed endpoint check returns `none`. Otherwise the Boolean result
decides motion with all labelled sites distinct throughout.

The eager arithmetic meter includes generation of the index list and
two quadratic checks for repeated tip positions. It assumes direct
access to coordinate and contact records and unit-cost exact rational
arithmetic. The number of bits in those quantities is outside this cost.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonCage.Runtime
variable {n : ℕ} {E : Type} (D : Data (Fin n) E) (p q : QSites (Fin n))

def fullPathM : Meter (Option Bool) :=
  (tipIndicesM n).next fun xs =>
    let input := { D with xs := xs }
    let distinct := (tipsApartM xs p).and (tipsApartM xs q)
    let ready := (unitOp (decide (0 < n))).and distinct
    ready.both (input.safePathM p q) fun ok result => if ok then result else none

theorem fullPathM_steps :
    (D.fullPathM p q).steps = 18*n^2 + 170*n + 62*D.es.length + 128 := by
  simp only [fullPathM,Meter.next,Meter.both,Meter.and,unitOp,tipIndicesM_steps,tipIndicesM_out,
    tipsApartM_steps,safePathM_steps,List.length_finRange]
  ring

private def canonical : Data (Fin n) E := { D with xs := List.finRange n }

private theorem canonical_listed (hn : 0 < n) : D.canonical.Listed :=
  ⟨List.ne_nil_of_mem (List.mem_finRange (⟨0,hn⟩ : Fin n)),List.mem_finRange⟩

private theorem fullPathM_out :
    (D.fullPathM p q).out =
      if 0 < n ∧ (tipsApartM (List.finRange n) p).out = true ∧
          (tipsApartM (List.finRange n) q).out = true
      then (D.canonical.safePathM p q).out else none := by
  simp only [fullPathM,Meter.next,Meter.both,Meter.and,unitOp,tipIndicesM_out,
    Bool.and_eq_true,decide_eq_true_eq,canonical]

private theorem prepared (hn : 0 < n) (v : D.Valid) (hp : realSites p ∈ D.region) :
    (tipsApartM (List.finRange n) p).out = true ↔ Function.Injective (realSites p) :=
  tipsApartM_iff (canonical_listed D hn) v List.mem_finRange hp

theorem fullPathM_none :
    (D.fullPathM p q).out = none ↔
      ¬ (0 < n ∧ D.Valid ∧ realSites p ∈ D.safeRegion ∧ realSites q ∈ D.safeRegion) := by
  rw [fullPathM_out,ite_eq_right_iff]
  constructor
  · rintro h ⟨hn,v,⟨hp,ip⟩,⟨hq,iq⟩⟩
    have checks := h ⟨hn,(prepared D p hn v hp).mpr ip,(prepared D q hn v hq).mpr iq⟩
    exact (safePathM_none (canonical_listed D hn)).mp checks ⟨v,hp,hq⟩
  rintro bad ⟨hn,a,b⟩
  apply (safePathM_none (canonical_listed D hn)).mpr
  rintro ⟨v,hp,hq⟩
  exact bad ⟨hn,v,⟨hp,(prepared D p hn v hp).mp a⟩,⟨hq,(prepared D q hn v hq).mp b⟩⟩

theorem fullPathM_true :
    (D.fullPathM p q).out = some true ↔
      0 < n ∧ D.Valid ∧ JoinedIn D.safeRegion (realSites p) (realSites q) := by
  by_cases good : 0 < n ∧ D.Valid ∧ realSites p ∈ D.safeRegion ∧ realSites q ∈ D.safeRegion
  · obtain ⟨hn,v,⟨hp,ip⟩,⟨hq,iq⟩⟩ := good
    rw [fullPathM_out,if_pos ⟨hn,(prepared D p hn v hp).mpr ip,(prepared D q hn v hq).mpr iq⟩,
      and_iff_right hn]
    exact safePathM_true (canonical_listed D hn) (List.nodup_finRange n) ip iq
  rw [(fullPathM_none D p q).mpr good]
  exact iff_of_false (by decide) fun h => good ⟨h.1,h.2.1,h.2.2.mem⟩

theorem fullPathM_false :
    (D.fullPathM p q).out = some false ↔
      (0 < n ∧ D.Valid ∧ realSites p ∈ D.safeRegion ∧ realSites q ∈ D.safeRegion) ∧
      ¬ JoinedIn D.safeRegion (realSites p) (realSites q) := by
  have yes := fullPathM_true D p q
  have bad := fullPathM_none D p q
  cases e : (D.fullPathM p q).out with
  | none => grind
  | some x => cases x <;> grind

assert_kernel_only fullPathM_steps
assert_kernel_only fullPathM_none
assert_kernel_only fullPathM_true
assert_kernel_only fullPathM_false

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
