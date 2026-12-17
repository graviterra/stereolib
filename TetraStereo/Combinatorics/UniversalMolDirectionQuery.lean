import TetraStereo.Combinatorics.UniversalMolDirectionCompile
import TetraStereo.Combinatorics.UniversalMolGuardSparse

/-!
# One spatial decision for directional bonds, tetrahedral marks and graph embedding

All positions, including the added hydrogens, are shared by all constraints.
Named carriers are independent of CIP ranks.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter HexagonStrip
open MolQuery (PointMap Report Rows Policy Supply Cert expanded restrictTo)

variable (m : RawMolecule) (law : MolPairs.Law) (extra : Rows m) (strict : Bool)

def Supported := MolFrame.Supported m ∧ Admitted m

def Holds (p : PointMap m) :=
  MolQuery.Holds m law extra p ∧ Directions m p ∧ (strict = true → MolDecalin.Embedded m p)

def guardRows : Rows m := if strict then MolGuard.sparseRows m else []

def build? : Option (Rows m) := do
  let fs ← MolFrame.compile? m
  let ds ← compile? m
  return MolPairs.constraints m law ++ (fs ++ (ds ++ (guardRows m strict ++ extra)))

theorem build_iff (exact : m.WrittenNeighborExact) :
    (build? m law extra strict).isSome = true ↔ Supported m := by
  rw [Supported,← MolFrame.supported_iff m exact,← admitted_iff,build?]
  cases MolFrame.compile? m <;> cases compile? m <;> simp

theorem plain_build (h : MolQuery.plain m = true) :
    build? m law extra false = MolQuery.build? m law extra := by
  simp only [build?,MolQuery.build?,h,if_true,plain_compile m h]
  cases MolFrame.compile? m <;> simp [guardRows]

theorem realizes_iff {cs : Rows m} (h : build? m law extra strict = some cs) (p : PointMap m) :
    Realizes cs p ↔ Holds m law extra strict p := by
  unfold build? at h
  cases ef : MolFrame.compile? m with
  | none => simp [ef] at h
  | some fs =>
    cases ed : compile? m with
    | none => simp [ef,ed] at h
    | some ds =>
      simp [ef,ed] at h
      subst cs
      have f := MolFrame.compile_iff m p
      have d := directions_iff m p
      simp only [ef,ed,Every,Option.some.injEq,exists_eq_left'] at f d
      simp only [Realizes,Holds,MolQuery.Holds,List.forall_mem_append,
        MolPairs.constraints_iff, f,d]
      have g (inj : Function.Injective p) :
          (∀ c ∈ guardRows m strict, c.Holds p) ↔ (strict = true → MolDecalin.Embedded m p) := by
        cases strict <;> simp [guardRows,MolGuard.sparseRows_iff m p inj]
      constructor
      · rintro ⟨inj,pairs,frames,ok,guard,more⟩
        exact ⟨⟨inj,pairs,frames,more⟩,ok,(g inj).mp guard⟩
      · rintro ⟨⟨inj,pairs,frames,more⟩,ok,guard⟩
        exact ⟨inj,pairs,frames,ok,(g inj).mpr guard,more⟩

def query (q : Option (Report m)) : Option Bool :=
  (build? m law extra strict).map fun cs =>
    match q with
    | none => solve (List.finRange m.atomCount) cs
    | some r => check (List.finRange m.atomCount) cs r

def Request (q : Option (Report m)) (P : PointMap m → Prop) : Prop :=
  match q with
  | none => ∃ p, P p
  | some r => P (decode fun i => ↑(r i))

theorem query_iff (exact : m.WrittenNeighborExact) (q : Option (Report m)) (b : Bool) :
    query m law extra strict q = some b ↔
      Supported m ∧ (b = true ↔ Request m q (Holds m law extra strict)) := by
  rw [← build_iff m law extra strict exact,query]
  cases h : build? m law extra strict with
  | none => simp
  | some cs =>
    have all : ∀ i : Fin m.atomCount, i ∈ List.finRange m.atomCount := List.mem_finRange
    simp only [Option.map_some,Option.some.injEq,Option.isSome_some,true_and]
    have e := realizes_iff m law extra strict h
    cases q with
    | none =>
      simp only [Request,← e,← UniversalStereo.solve_iff _ _ all]
      cases b <;> cases solve (List.finRange m.atomCount) cs <;> simp
    | some r =>
      simp only [Request,← e,← UniversalStereo.check_iff _ _ r all]
      cases b <;> cases check (List.finRange m.atomCount) cs r <;> simp

def run (src : String) (spec : Policy) (report : Option Supply) (embed : Bool := true) :
    Except ParserError (Option Bool) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error e => .error e
  | .ok c =>
    let g := expanded c
    .ok (query g (spec.law g) (spec.extra g) embed (report.map (restrictTo g)))

def SourcePose (c : Cert) (spec : Policy) (embed : Bool) (p : PointMap (expanded c)) : Prop :=
  MolQuery.SourcePose c spec p ∧ Directions (expanded c) p ∧
    (embed = true → MolDecalin.Embedded (expanded c) p)

theorem source_iff (c : Cert) (spec : Policy) (p : PointMap (expanded c)) :
    SourcePose c spec strict p ↔
      Holds (expanded c) (spec.law (expanded c)) (spec.extra (expanded c)) strict p := by
  simp only [SourcePose,Holds,MolQuery.source_iff]

variable {src : String} {c : Cert} (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
include parse

theorem run_iff (spec : Policy) (r : Option Supply) (b : Bool) :
    run src spec r strict = .ok (some b) ↔ Supported (expanded c) ∧
      (b = true ↔ Request (expanded c) (r.map (restrictTo (expanded c))) (SourcePose c spec strict)) := by
  unfold run
  rw [parse]
  simp only [Except.ok.injEq]
  rw [query_iff (expanded c) _ _ _ c.result.parsed.withExplicitHydrogens_writtenNeighborExact]
  cases r <;> simp only [Request,Option.map_none,Option.map_some,source_iff]

theorem unsupported (spec : Policy) (r : Option Supply) :
    run src spec r strict = .ok none ↔ ¬ Supported (expanded c) := by
  rw [← build_iff (expanded c) (spec.law (expanded c)) (spec.extra (expanded c)) strict
    c.result.parsed.withExplicitHydrogens_writtenNeighborExact]
  unfold run
  rw [parse]
  simp [query]

theorem accepts (spec : Policy) (r : Supply)
    (pass : run src spec (some r) strict = .ok (some true)) :
    run src spec none strict = .ok (some true) := by
  obtain ⟨dom,h⟩ := (run_iff strict parse spec (some r) true).mp pass
  exact (run_iff strict parse spec none true).mpr ⟨dom,iff_of_true rfl ⟨_,h.mp rfl⟩⟩

theorem legacy (spec : Policy) (r : Option Supply) (plain : MolQuery.plain (expanded c) = true) :
    run src spec r false = MolQuery.run src spec r := by
  unfold run MolQuery.run
  rw [parse]
  cases r <;> simp only [query,plain_build _ _ _ plain,Option.map_none,Option.map_some,
    MolQuery.solve?,MolQuery.check?]

assert_kernel_only build_iff
assert_kernel_only plain_build
assert_kernel_only realizes_iff
assert_kernel_only query_iff
assert_kernel_only source_iff
assert_kernel_only run_iff
assert_kernel_only unsupported
assert_kernel_only accepts
assert_kernel_only legacy

end TetraStereo.Combinatorics.UniversalStereo.MolDirection
