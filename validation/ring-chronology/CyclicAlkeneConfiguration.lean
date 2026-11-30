import TetraStereo.Engine.RingAlkeneLocality

/-! Published ring geometries and two same-coordinate remote-substitution experiments. -/
namespace RingAlkeneConfigurationWitness
open TetraStereo.OneCenter TetraStereo.Engine
open RingAlkeneLocality RingAlkeneConfiguration

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private abbrev Entry := List String × List (List Nat) × List (List Int)

elab "alkeneEntry%" name:str : term => do
  let data := (include_str "random-rings/cyclic-alkene-configuration/cases.jsonl") ++ "\n" ++
    (include_str "random-rings/endocyclic-closure/cases.jsonl")
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      match Lean.Json.parse line >>= Lean.fromJson? (α := Fixture) with
      | .error msg => throwError "{msg}"
      | .ok f =>
        if f.name == name.getString then
          unless f.atoms.all (fun z => z == "C" || z == "H" || z == "O") &&
            f.bonds.all (fun b => b.length == 3 && (b[2]? == some 1 || b[2]? == some 2)) &&
            f.points.length == f.atoms.length && f.points.all (fun p => p.length == 3) do
            throwError "invalid endocyclic fixture"
          return Lean.toExpr ((f.atoms,f.bonds,f.points) : Entry)
  throwError "missing endocyclic fixture {name.getString}"

private def mol (e : Entry) : RawMolecule where
  atoms := e.1.map fun s => AtomSpec.aliphatic (if s == "C" then .C else if s == "O" then .O else .H)
  bonds := e.2.1.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def coords (e : Entry) : SpatialConfiguration :=
  ⟨e.2.2.map fun p => ⟨((p[0]! : Int) : ℚ)/10000,((p[1]! : Int) : ℚ)/10000,
    ((p[2]! : Int) : ℚ)/10000⟩⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def forkH : Site := ⟨mol (alkeneEntry% "distal-H"),48,36,19,37⟩
private def forkMe : Site := {forkH with mol := mol (alkeneEntry% "distal-methyl")}
private def decylH : Site := ⟨mol (alkeneEntry% "decyl-H"),35,16,30,38⟩
private def decylMe : Site := {decylH with mol := mol (alkeneEntry% "decyl-methyl")}

private def forkFrame : RingAlkeneConfiguration.Frame := ⟨[48,19,21,2,42,8,39,36],19,37,39,22⟩
private def decylFrame : RingAlkeneConfiguration.Frame := ⟨[35,30,15,10,36,19,42,48,50,16],30,38,50,56⟩

private theorem admissible (s : Site) (f : RingAlkeneConfiguration.Frame) (hs : supported s.mol = true)
    (hf : (frame? s.mol s.near s.far).map Subtype.val = some f)
    (ha : f.leftRing = s.ring) (hb : f.leftOther = s.pendant) : s.Admitted :=
  ⟨hs,f,hf,ha,hb⟩

private theorem fh : forkH.Admitted :=
  admissible _ forkFrame (by decide +kernel) (by decide +kernel) rfl rfl
private theorem fm : forkMe.Admitted :=
  admissible _ forkFrame (by decide +kernel) (by decide +kernel) rfl rfl
private theorem dh : decylH.Admitted :=
  admissible _ decylFrame (by decide +kernel) (by decide +kernel) rfl rfl
private theorem dm : decylMe.Admitted :=
  admissible _ decylFrame (by decide +kernel) (by decide +kernel) rfl rfl

private def agreesOn (s t : Site) (ids : List Nat) : Bool :=
  ids.all fun v =>
    s.mol.atomZAt v == t.mol.atomZAt v &&
    (v == s.near || v == s.far ||
      (s.mol.writtenNeighbors v == t.mol.writtenNeighbors v &&
        (s.mol.writtenNeighbors v).all fun w =>
          ids.contains w && s.mol.bondOrder v w == t.mol.bondOrder v w))

private theorem agreement {s t : Site} (ids : List Nat) (near : s.near = t.near)
    (far : s.far = t.far) (ok : agreesOn s t ids = true) :
    FragmentAgreement s t (fun v => v ∈ ids) := by
  simp [agreesOn,List.all_eq_true] at ok
  exact ⟨near,far,fun v hv => (ok v hv).1,fun v hv hn hf => by
    simpa [hn,hf] using (ok v hv).2⟩

private theorem keys_unchanged (s t : Site) (ids : List Nat)
    (near : s.near = t.near) (far : s.far = t.far)
    (r : s.ring = t.ring) (p : s.pendant = t.pendant)
    (ok : agreesOn s t ids = true) (hr : s.ring ∈ ids) (hp : s.pendant ∈ ids)
    (more : s.mol.atomCount ≤ t.mol.atomCount) (formed : (detached? s).isSome = true) :
    detached? s = detached? t := by
  cases h : detached? s with
  | none => simp [h] at formed
  | some pair => exact (detached_preserved (agreement ids near far ok) r p hr hp more pair h).symm

private def forkRegion := (List.range forkH.mol.atomCount).erase 22
private def decylRegion := (List.range decylH.mol.atomCount).erase 56

private theorem fork_keys (formed : (detached? forkH).isSome = true) : detached? forkH = detached? forkMe :=
  keys_unchanged _ _ forkRegion rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) formed

private theorem decyl_keys (formed : (detached? decylH).isSome = true) : detached? decylH = detached? decylMe :=
  keys_unchanged _ _ decylRegion rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) formed

theorem detached_pairs :
    ((detached? forkH).isSome ∧ detached? forkH = detached? forkMe) ∧
    ((detached? decylH).isSome ∧ detached? decylH = detached? decylMe) := by
  have f : (detached? forkH).isSome = true := by decide +kernel
  have d : (detached? decylH).isSome = true := by decide +kernel
  exact ⟨⟨f,fork_keys f⟩,⟨d,decyl_keys d⟩⟩

theorem fork_switch :
    RingAlkeneLocality.order? .independent true forkH = some .lt ∧
    RingAlkeneLocality.order? .independent true forkMe = some .gt := by decide +kernel

theorem decyl_switch :
    RingAlkeneLocality.order? .suppressPi true decylH = some .lt ∧
    RingAlkeneLocality.order? .suppressPi true decylMe = some .gt := by decide +kernel

/-- The hypothesis is equality of both independently built complete
sphere tables after detaching from the core. Both counterexamples are
admitted carbon rings. The only surviving one of the five conventions
is the whole-bond construction. -/
theorem locality_iff (c : Convention) : DetachmentLocal c ↔ c = .wholeBond :=
  unique_of_interventions _ _ _ _ fh fm dh dm detached_pairs.1.1 detached_pairs.2.1
    detached_pairs.1.2 detached_pairs.2.2 (by simp [fork_switch]) (by simp [decyl_switch]) c

private theorem fork_stable {c : Convention} (h : RemoteStable c) (first : Bool) :
    RingAlkeneLocality.order? c first forkH = RingAlkeneLocality.order? c first forkMe :=
  h _ _ (fun v => v ∈ forkRegion) fh fm (agreement _ rfl rfl (by decide +kernel)) rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) detached_pairs.1.1 first

private theorem decyl_stable {c : Convention} (h : RemoteStable c) (first : Bool) :
    RingAlkeneLocality.order? c first decylH = RingAlkeneLocality.order? c first decylMe :=
  h _ _ (fun v => v ∈ decylRegion) dh dm (agreement _ rfl rfl (by decide +kernel)) rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) detached_pairs.2.1 first

/-- Of the five tested conventions, only the whole-bond cut respects every
remote change preserving the original ligand atoms and their exterior bonds. -/
theorem remote_stable_iff (c : Convention) : RemoteStable c ↔ c = .wholeBond := by
  constructor
  · intro h
    have fork : RingAlkeneLocality.order? .independent true forkH ≠
        RingAlkeneLocality.order? .independent true forkMe := by simp [fork_switch]
    have decyl : RingAlkeneLocality.order? .suppressPi true decylH ≠
        RingAlkeneLocality.order? .suppressPi true decylMe := by simp [decyl_switch]
    cases c with
    | independent => exact (fork (fork_stable h true)).elim
    | firstRoot => exact (fork (fork_stable h true)).elim
    | secondRoot => exact (fork (fork_stable h false)).elim
    | suppressPi => exact (decyl (decyl_stable h true)).elim
    | wholeBond => rfl
  · rintro rfl
    exact remoteStable_of_local whole_local

private def reading (e : Entry) (p q : Nat) := do
  let r ← RingAlkeneConfiguration.fromRaw? (mol e) (coords e) p q
  return (r.ringGeometry?,r.cip?,r.preferred?)

theorem fixed_cis_E :
    reading (alkeneEntry% "tert-butylcyclohexene") 19 23 =
      some (some .cis,some ⟨.E,.E,.E,.E⟩,some .omitted) := by decide +kernel

theorem published_conjugated_diene :
    reading (alkeneEntry% "bluebook-diene") 0 1 =
      some (some .cis,some ⟨.Z,.Z,.Z,.Z⟩,some (.assigned .Z)) ∧
    reading (alkeneEntry% "bluebook-diene") 2 3 =
      some (some .trans,some ⟨.E,.E,.E,.E⟩,some (.assigned .E)) := by decide +kernel

/-- Whether the ring-side references are cis, as recovered by a reader of
an encoded E/Z label with the specified choice at the substituted end.
The ring always outranks hydrogen at the other end. -/
private def decodeRingCis (name : AlkeneEZ) (pendantSenior : Bool) : Bool :=
  (name == .Z) != pendantSenior

/-- Name a physical geometry starting fresh and decode it with the
single-copy convention. A round trip inverts *both* cis and trans exactly
when L ≥ r, with L=t+1 and r=k+2. The statement concerns sequence-rule
profiles, independently of any database's behavior on unobserved inputs. -/
theorem fresh_single_copy_roundtrip (t k : Nat) (cis : Bool) :
    let pendant := RingMonoalkeneReport.Exocyclic.chainProfile t [1,1,1]
    let fresh := compare pendant (RingMonoalkeneReport.Exocyclic.chainProfile k [6,6,1])
    let singleCopy := compare pendant (RingMonoalkeneReport.Exocyclic.chainProfile k [6,1,0])
    decodeRingCis (RingEndocyclicClosure.descriptor cis (fresh != .gt) true) (singleCopy == .gt) =
      (if k+2 ≤ t+1 then !cis else cis) := by
  dsimp only
  rw [(RingEndocyclicClosure.straight_profiles t k).1, no_axis_duplicate_threshold]
  by_cases h : k < t
  · have n : k+2 ≤ t+1 := by omega
    cases cis <;> simp [h,n,decodeRingCis,RingEndocyclicClosure.descriptor]
  · have n : ¬ k+2 ≤ t+1 := by omega
    cases cis <;> simp [h,n,decodeRingCis,RingEndocyclicClosure.descriptor]

/-- Saved ring-cis constitution corresponding to PubChem CID 140927347.
All four histories, the fifth control, and the conservative naming result
are measured directly on the written molecule and coordinates. -/
theorem octyl_name_collision :
    (RingAlkeneConfiguration.fromRaw? (mol (alkeneEntry% "exocyclic-003"))
        (coords (alkeneEntry% "exocyclic-003")) 13 7).map
      (fun r => (r.ringGeometry?,r.cip?,r.withoutAxisDuplicate?,r.preferred?)) =
      some (some .cis,some ⟨.Z,.E,.E,.Z⟩,some .E,none) := by decide +kernel

end RingAlkeneConfigurationWitness
assert_kernel_only RingAlkeneConfigurationWitness.locality_iff
assert_kernel_only RingAlkeneConfigurationWitness.fixed_cis_E
assert_kernel_only RingAlkeneConfigurationWitness.published_conjugated_diene
assert_kernel_only RingAlkeneConfigurationWitness.remote_stable_iff
assert_kernel_only RingAlkeneConfigurationWitness.fresh_single_copy_roundtrip
assert_kernel_only RingAlkeneConfigurationWitness.octyl_name_collision
