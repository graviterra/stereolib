import TetraStereo.Combinatorics.UniversalOrbitPuckerWalk

/-! # One achiral class and continuum many chiral classes -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror Cardinal

theorem mirror_frame (m : Marking (Fin 5)) (q : Frame) :
    orbit m false (place (mirror q)) = orbit m false (-place q) :=
  proper_orbit (Cut.reverse_frame q)

theorem gate_class {p q : Axes} (hp : p ∈ space) (hq : q ∈ space)
    (a : ¬ Chiral paired p) (b : ¬ Chiral paired q) :
    orbit paired false p = orbit paired false q := by
  obtain ⟨x,z,h,u⟩ := at_gate hp (not_ne_iff.mp (mt (gate_iff hp).mpr a))
  obtain ⟨y,w,g,v⟩ := at_gate hq (not_ne_iff.mp (mt (gate_iff hq).mpr b))
  have ep : orbit paired false p = orbit paired false (place ((x,z),(x,z))) :=
    proper_orbit (by rw [place,decode_encode]; exact u)
  have eq : orbit paired false q = orbit paired false (place ((y,w),(y,w))) :=
    proper_orbit (by rw [place,decode_encode]; exact v)
  obtain ⟨rfl,rfl|rfl⟩ := gate_parameters h g
  · exact ep.trans eq.symm
  exact ep.trans ((mirror_frame paired ((x,w),(x,w))).trans
    ((orbit_neg eq).symm.trans (not_ne_iff.mp b).symm))

def gates := {p | p ∈ space ∧ Is paired space p .achiral}
def forced := {p | p ∈ space ∧ Is paired space p .forced}

theorem one_gate : #(orbit paired false '' gates) = 1 := by
  obtain ⟨p,hp,c⟩ := gate_exists
  have e : orbit paired false '' gates = {orbit paired false p} := by
    ext t
    constructor
    · rintro ⟨q,⟨hq,d⟩,rfl⟩
      exact gate_class hq hp d c
    rintro (rfl : t = _)
    exact ⟨p,⟨hp,c⟩,rfl⟩
  rw [e,mk_singleton]

theorem continuum (m : Marking (Fin 5)) (r : Bool) :
    #(orbit m r '' space) = 𝔠 := by
  have moves : ¬ ∀ y, JoinedIn (domain request) sample y →
      readings (distances allSites) sample = readings (distances allSites) y := by
    intro h
    exact chiral ((in_space _).mp sample_mem)
      (((proper_constancy allSites sites_full request sample).mp h) _ (mirror_path sample_mem))
  push Not at moves
  obtain ⟨y,path,ne⟩ := moves
  rw [ne_eq,distances_iff allSites sites_full] at ne
  push Not at ne
  obtain ⟨i,j,d⟩ := ne
  apply le_antisymm (coordinate_bound _ _)
  apply sweep_lower squareAt _ (fun _ _ _ _ e => orbit_support e) d
  intro t ht
  obtain ⟨z,hz,e⟩ := sweep path (pairSquare i j) (t := t) (by simpa using ht)
  exact ⟨z,hz.target_mem,(i,j),by simpa [squareAt] using e⟩

theorem all_forced : #(orbit paired false '' forced) = 𝔠 := by
  have e : space = gates ∪ forced := by
    ext p
    constructor
    · intro h
      exact (forced_or_achiral h).symm.imp (fun a => ⟨h,a⟩) (fun b => ⟨h,b⟩)
    rintro (h|h) <;> exact h.1
  have h := continuum paired false
  rw [e,image_union] at h
  have b := (mk_union_le _ _).trans' h.ge
  rw [one_gate] at b
  apply le_antisymm (coordinate_bound _ _)
  apply le_of_not_gt
  exact fun z => (add_lt_of_lt aleph0_lt_continuum.le
    (one_lt_aleph0.trans aleph0_lt_continuum) z).not_ge b

theorem computed_gate_count : countOutcome allSites paired request .achiral = some 1 := by
  have h := (countOutcome_spec paired request sites_full .achiral).symm.trans one_gate
  cases e : countOutcome allSites paired request .achiral with
  | none =>
    rw [e] at h
    exact ((one_lt_aleph0.trans aleph0_lt_continuum).ne' h).elim
  | some n =>
    rw [e] at h
    exact congrArg some (by exact_mod_cast (show (n : Cardinal) = 1 from h))

theorem computed_forced_count : countOutcome allSites paired request .forced = none := by
  have h := (countOutcome_spec paired request sites_full .forced).symm.trans all_forced
  cases e : countOutcome allSites paired request .forced with
  | none => rfl
  | some n =>
    rw [e] at h
    exact (((natCast_lt_aleph0 (n := n)).trans aleph0_lt_continuum).ne h).elim

theorem sign_switch : solve allSites labelled request = none ∧
    (solve allSites paired request).isSome = true := by
  constructor
  · apply not_not.mp
    apply Option.isSome_iff_ne_none.not.mp
    rw [solve_iff sites_full]
    rintro ⟨_,p,nz⟩
    exact p.no_bypass nz sample sample_mem same_ring.1
  exact (solve_iff sites_full _ _).mpr
    ⟨hand,descriptor _,fun _ h => (gate_iff h.1).mp h.2⟩

assert_kernel_only mirror_frame
assert_kernel_only gate_class
assert_kernel_only one_gate
assert_kernel_only continuum
assert_kernel_only all_forced
assert_kernel_only computed_gate_count
assert_kernel_only computed_forced_count
assert_kernel_only sign_switch
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
