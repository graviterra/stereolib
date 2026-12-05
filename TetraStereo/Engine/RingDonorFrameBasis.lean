import TetraStereo.Engine.RingAlkeneDonors
import TetraStereo.Engine.RingOccurrenceHandParity

/-! A repeated donor needs one coordinate measurement for each distinct
physical tetrahedron. A dependent site may choose a different order on
the reflection. The relative permutation transports its hand, including
an undefined signed volume. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingDonorFrameBasis
open OneCenter RingAlkeneDonors
open RingRetainedStereoDecision (ArmProfile)
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private rayOrder? Site.labels? profile? Forest.entries packProfile from TetraStereo.Engine.RingAlkeneDonors
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity

private theorem mapM_ids {α β : Type} {f : α → Option β} {a : α → Nat} {b : β → Nat}
    (point : ∀ x y, f x = some y → b y = a x) {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : ys.map b = xs.map a := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,eqn⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eqn
    simp [point x y hy,ih ht]

/-- A successful dynamic ranking only permutes the original physical rays. -/
private theorem ranked_perm {cs : List ArmProfile} {rev : Bool} {rays : List Ray} {o : List Nat}
    (ok : rayOrder? cs rev rays = some (some o)) : o.Perm (rays.map Ray.atom) := by
  unfold rayOrder? at ok
  obtain ⟨rs,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  have ids : rs.map (fun r => r.2.1) = rays.map Ray.atom := by
    apply mapM_ids _ found
    intro a b h
    obtain ⟨row,_,eqn⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eqn
    rfl
  split at ok
  · change some none = some (some o) at ok
    cases Option.some.inj ok
  · let sorted := CentresRing.replayListSort (fun (a b : Nat × Nat × Nat) => a.1 ≥ b.1) rs
    have perm : sorted.Perm rs := by rw [show sorted = _ from CentresRing.replayListSort_eq ..]; apply List.mergeSort_perm
    dsimp only [pure_bind] at ok
    split at ok
    · rename_i a b c d eqn
      obtain ⟨_,_,eqn'⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp eqn'
      obtain rfl := Option.some.inj (Option.some.inj done)
      rw [← ids]
      simpa [sorted,eqn] using perm.map (fun r => r.2.1)
    · cases ok

private def canonical (o : List Nat) := CentresRing.replayListSort (fun a b => a ≤ b) o

private theorem canonical_perm (o : List Nat) : (canonical o).Perm o := by
  rw [canonical,CentresRing.replayListSort_eq]
  apply List.mergeSort_perm

private theorem canonical_eq {a b : List Nat} (h : a.Perm b) : canonical a = canonical b := by
  unfold canonical
  rw [CentresRing.replayListSort_eq,CentresRing.replayListSort_eq]
  exact ((List.mergeSort_perm ..).trans (h.trans (List.mergeSort_perm ..).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_mergeSort' (· ≤ ·) _)

private def localOrder : Site → Option (List Nat)
  | .absent => none
  | .fixed o => some o
  | .dependent rays => some (rays.map Ray.atom)

/-- One canonical order per distinct set of physical neighbours in the
compiled trees, as far as the production comparison can descend. -/
def orders : Nat → Tree → List (List Nat)
  | 0,_ => []
  | d+1,.node s kids => ((localOrder s).map canonical).toList ++
    (Forest.entries kids).flatMap fun (_,_,t) => orders d t

def basis (depth : Nat) (x y : Tree) := (orders depth x ++ orders depth y).dedup

/-- The sorted coordinates give the sign once. Every other ordering of
those four atoms follows by the parity of its permutation. -/
def recover (sign : Hands) (o : List Nat) : Option RS :=
  let c := canonical o
  if RawMolecule.permutationIsEven c = RawMolecule.permutationIsEven o then sign c else (sign c).map RS.swap

private theorem recover_correct (g : Geometry) (o : List Nat) (four : o.length = 4) (nd : o.Nodup) :
    recover (readback? g) o = readback? g o := by
  let h := canonical_perm o
  exact (relative_readback g h (h.length_eq.trans four) (h.nodup_iff.mpr nd)).symm

private theorem labels_congr (f g : Hands) (cs : List ArmProfile) (s : Site)
    (agree : ∀ b, localOrder s = some b → ∀ o, o.Perm b → f o = g o) :
    Site.labels? f cs s = Site.labels? g cs s := by
  cases s with
  | absent => rfl
  | fixed o => simp [Site.labels?,agree o rfl o (.refl o)]
  | dependent rays =>
    cases a : rayOrder? cs false rays <;> cases b : rayOrder? cs true rays <;>
      simp only [Site.labels?,a,b] <;> try rfl
    rename_i l r
    cases l <;> cases r <;> try rfl
    rename_i l r
    dsimp only [Bind.bind,Option.bind]
    rw [agree _ rfl l (ranked_perm a),agree _ rfl r (ranked_perm b)]

private theorem profile_congr (f g : Hands) (d sh de : Nat) (t : Tree)
    (agree : ∀ c ∈ orders d t, ∀ o, o.Perm c → f o = g o) :
    profile? f d sh de t = profile? g d sh de t := by
  induction d generalizing sh de t with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,kids⟩ := t
    have kidsEq := RingFrameTransport.mapM_congr_mem
      (fun (x : Nat × Nat × Tree) => profile? f d x.1 x.2.1 x.2.2)
      (fun (x : Nat × Nat × Tree) => profile? g d x.1 x.2.1 x.2.2)
      (Forest.entries kids) (fun x mem => ih _ _ _ fun c hc o perm =>
        agree c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,mem,hc⟩)) o perm)
    have localEq (cs : List ArmProfile) := labels_congr f g cs s fun b hb o perm =>
      agree (canonical b) (List.mem_append_left _ (by simp [hb])) o (perm.trans (canonical_perm b).symm)
    simp only [profile?,kidsEq,localEq]

/-- For every admitted pair of compiled donor trees, all coordinate tables
factor through the hands of this finite basis. The equality covers every
deciding rule, signed score, exact tie and unavailable comparison. -/
theorem compare_from_basis (d : Nat) (x y : Tree) (geom : Geometry) (sign : Hands)
    (valid : ∀ c ∈ basis d x y, c.length = 4 ∧ c.Nodup)
    (seen : ∀ c ∈ basis d x y, sign c = readback? geom c) :
    compareHands? d x y (recover sign) = compareTrees? d x y geom := by
  have same (c : List Nat) (mem : c ∈ basis d x y) (o : List Nat) (perm : o.Perm c)
      (sorted : canonical o = c) : recover sign o = readback? geom o := by
    rw [← recover_correct geom o (perm.length_eq.trans (valid c mem).1) (perm.nodup_iff.mpr (valid c mem).2)]
    simp [recover,sorted,seen c mem]
  have lift (t : Tree) (inside : ∀ c ∈ orders d t, c ∈ basis d x y) (sh de : Nat)
      (sorted : ∀ c ∈ orders d t, canonical c = c) :
      profile? (recover sign) d sh de t = profile? (readback? geom) d sh de t :=
    profile_congr _ _ _ _ _ _ fun c hc o perm => same c (inside c hc) o perm ((canonical_eq perm).trans (sorted c hc))
  have sorted (n : Nat) (t : Tree) : ∀ c ∈ orders n t, canonical c = c := by
    induction n generalizing t with
    | zero => simp [orders]
    | succ n ih =>
      obtain ⟨s,kids⟩ := t
      intro c hc
      rcases List.mem_append.mp hc with head | tail
      · cases v : localOrder s with
        | none => simp [v] at head
        | some w =>
          obtain rfl : c = canonical w := by simpa [v] using head
          exact canonical_eq (canonical_perm w)
      · obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp tail
        exact ih z.2.2 c mem
  simp only [compareTrees?,compareHands?,
    lift x (fun c hc => by simp [basis,hc]) 0 0 (sorted d x),
    lift y (fun c hc => by simp [basis,hc]) 0 0 (sorted d y)]

/-- Read each distinct quartet once. A flat tetrahedron or missing
coordinate supplies an undefined hand wherever the quartet is visited. -/
def measure (bs : List (List Nat)) (g : Geometry) : List (List Nat × Option RS) :=
  bs.map fun c => (c, readback? g c)

private theorem lookup_measure (bs : List (List Nat)) (g : Geometry) (c : List Nat) (mem : c ∈ bs) :
    ((measure bs g).lookup c).join = readback? g c := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases same : c = b
    · subst b
      simp [measure]
    · have tail := ih (List.mem_cons.mp mem |>.resolve_left same)
      simpa [measure,List.lookup,beq_eq_false_iff_ne.mpr same] using tail

def compareMeasured? (d : Nat) (x y : Tree) (g : Geometry) :=
  let readings := measure (basis d x y) g
  compareHands? d x y (recover (fun c => (readings.lookup c).join))

theorem measured_eq (d : Nat) (x y : Tree) (g : Geometry)
    (valid : ∀ c ∈ basis d x y, c.length = 4 ∧ c.Nodup) :
    compareMeasured? d x y g = compareTrees? d x y g :=
  compare_from_basis d x y g _ valid (lookup_measure _ g)

/-- Coordinate changes invisible on the finite basis preserve the entire
comparison, including its first deciding rule. -/
theorem same_on_basis (d : Nat) (x y : Tree) (g h : Geometry)
    (valid : ∀ c ∈ basis d x y, c.length = 4 ∧ c.Nodup)
    (agree : ∀ c ∈ basis d x y, readback? g c = readback? h c) :
    compareTrees? d x y g = compareTrees? d x y h :=
  (compare_from_basis d x y g (readback? g) valid (fun _ _ => rfl)).symm.trans
    (compare_from_basis d x y h (readback? g) valid agree)

end TetraStereo.Engine.RingDonorFrameBasis
assert_kernel_only TetraStereo.Engine.RingDonorFrameBasis.compare_from_basis
assert_kernel_only TetraStereo.Engine.RingDonorFrameBasis.measured_eq
assert_kernel_only TetraStereo.Engine.RingDonorFrameBasis.same_on_basis
