import TetraStereo.Combinatorics.UniversalMolJointSheetsFold
import TetraStereo.Combinatorics.UniversalShapeRigid
import TetraStereo.Combinatorics.UniversalStereo

/-!
# Labelled realizations modulo proper rigid motion

Each observation is either a squared separation or a signed determinant
of four ordered sites. All sites use one common three-dimensional pose.
The determinants retain the orientation when the sites span space. The
equivalence also covers lower dimensions and zero sites.

A finite image means that a finite family of valid representatives
covers all solutions under translation and proper rotation. This allows
an empty family for an infeasible request. Labels remain fixed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal HexagonStrip HexagonCage

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Feature (n : ℕ) := Pair n ⊕ (Pair n × Pair n)

def labels (n : ℕ) : List (Feature n) :=
  let pairs := (List.finRange n).product (List.finRange n)
  pairs.map Sum.inl ++ (pairs.product pairs).map Sum.inr

theorem labels_full (n : ℕ) : ∀ i, i ∈ labels n := by
  rintro (⟨i,j⟩|⟨⟨o,i⟩,j,k⟩) <;> simp [labels]

variable {n : ℕ}

def feature : Feature n → Expr (Coord (Fin n))
  | .inl (i,j) => UniversalCarbon.sqExpr (UniversalCarbon.minus (position i) (position j))
  | .inr ((o,i),j,k) =>
    UniversalCarbon.detExpr (UniversalCarbon.minus (position i) (position o))
      (UniversalCarbon.minus (position j) (position o))
      (UniversalCarbon.minus (position k) (position o))

noncomputable def values (p : Fin n → V) : Feature n → ℝ
  | .inl (i,j) => ‖p i-p j‖^2
  | .inr ((o,i),j,k) => volumeAt o p i j k

theorem feature_eval (ρ : Coord (Fin n) → ℝ) (j : Feature n) :
    (feature j).eval ρ = values (decode ρ) j := by
  rcases j with ⟨i,j⟩|⟨⟨o,i⟩,j,k⟩
  · rw [feature,UniversalCarbon.eval_sqExpr,UniversalCarbon.realize_minus]
    rfl
  rw [feature,UniversalCarbon.eval_detExpr,UniversalCarbon.realize_minus,
    UniversalCarbon.realize_minus,UniversalCarbon.realize_minus]
  rfl

theorem values_iff (p q : Fin n → V) : values p = values q ↔ Proper p q := by
  constructor
  · intro eq
    cases isEmpty_or_nonempty (Fin n)
    · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
    obtain ⟨o⟩ := ‹Nonempty (Fin n)›
    exact (sameShape_iff o p q).mp ⟨fun i j => congrFun eq (.inl (i,j)),
      fun i j k => congrFun eq (.inr ((o,i),j,k))⟩
  intro pr
  funext j
  rcases j with ⟨i,j⟩|⟨⟨o,i⟩,j,k⟩
  · exact ((sameShape_iff i p q).mpr pr).1 i j
  exact ((sameShape_iff o p q).mpr pr).2 i j k

variable (cs : List (Constraint (Fin n)))

def query := UniversalStereo.compile (List.finRange n) cs

def image : Set (Feature n → ℝ) := Sheets.observations (query cs) feature

def FinitePoses : Prop :=
  ∃ reps : Finset (Fin n → V), (∀ q ∈ reps, Realizes cs q) ∧
    ∀ p, Realizes cs p → ∃ q ∈ reps, Proper p q

theorem encoded {p : Fin n → V} (ok : Realizes cs p) :
    (query cs).Holds (encode p) := by
  rw [query,compile_iff _ _ _ List.mem_finRange,decode_encode]
  exact ok

theorem image_iff (v : Feature n → ℝ) :
    v ∈ image cs ↔ ∃ p, Realizes cs p ∧ v = values p := by
  constructor
  · rintro ⟨ρ,ok,rfl⟩
    exact ⟨decode ρ,(compile_iff _ cs _ List.mem_finRange).mp ok,funext (feature_eval ρ)⟩
  rintro ⟨p,ok,rfl⟩
  refine ⟨encode p,encoded cs ok,?_⟩
  funext j
  rw [feature_eval,decode_encode]

theorem finite_iff : (image cs).Finite ↔ FinitePoses cs := by
  classical
  constructor
  · intro h
    choose! rep ok eq using (fun v hv => (image_iff cs v).mp hv)
    refine ⟨(h.image rep).toFinset,?_,?_⟩
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := (h.image rep).mem_toFinset.mp hq
      exact ok v hv
    intro p hp
    have mem := (image_iff cs (values p)).mpr ⟨p,hp,rfl⟩
    exact ⟨_,(h.image rep).mem_toFinset.mpr ⟨_,mem,rfl⟩,(values_iff _ _).mp (eq _ mem)⟩
  rintro ⟨reps,_,all⟩
  refine (reps.finite_toSet.image values).subset ?_
  intro v hv
  obtain ⟨p,hp,rfl⟩ := (image_iff cs v).mp hv
  obtain ⟨q,hq,pr⟩ := all p hp
  exact ⟨q,hq,((values_iff _ _).mpr pr).symm⟩

def finiteCheck : Bool :=
  Sheets.finiteCheck (coordinates (List.finRange n)) (query cs) feature (labels n)

theorem finiteCheck_iff : finiteCheck cs = true ↔ FinitePoses cs :=
  (Sheets.finiteCheck_iff _ _ _ _ (covers_coordinates _ List.mem_finRange)
    (labels_full n)).trans (finite_iff cs)

def packet : Sheets.Packet (Coord (Fin n)) (Feature n) :=
  Sheets.pack (coordinates (List.finRange n)) (query cs) feature (labels n)

noncomputable def probe (p : Fin n → V) : ℝ :=
  (packet cs).probe.eval (encode p)

theorem probe_weighted (p : Fin n → V) :
    probe cs p = Sheets.weighted (packet cs).terms (values p) := by
  unfold probe packet
  rw [Sheets.pack_weighted]
  simp only [feature_eval,decode_encode]

theorem same_probe_iff (finite : FinitePoses cs) {p q : Fin n → V}
    (hp : Realizes cs p) (hq : Realizes cs q) :
    probe cs p = probe cs q ↔ Proper p q := by
  rw [← values_iff,funext_iff]
  have e := Sheets.same_probe_iff (coordinates (List.finRange n)) (query cs)
    feature (labels n) (covers_coordinates _ List.mem_finRange) (labels_full n)
    ((finite_iff cs).mpr finite) (encoded cs hp) (encoded cs hq)
  simpa only [feature_eval,decode_encode,probe,packet] using e

theorem recover (finite : FinitePoses cs) {p : Fin n → V} (hp : Realizes cs p)
    (j : Feature n) :
    ((packet cs).decode j).eval (fun _ => probe cs p) = values p j := by
  have e := Sheets.pack_spec (coordinates (List.finRange n)) (query cs)
    feature (labels n) (covers_coordinates _ List.mem_finRange) (labels_full n)
    ((finite_iff cs).mpr finite) (encoded cs hp) j
  simpa only [feature_eval,decode_encode,probe,packet] using e

def support : Formula Unit :=
  Sheets.support (coordinates (List.finRange n)) (query cs) feature (labels n)

theorem support_iff (t : ℝ) :
    (support cs).Holds (fun _ => t) ↔ ∃ p, Realizes cs p ∧ probe cs p = t := by
  rw [support,Sheets.support_iff _ _ _ _ (covers_coordinates _ List.mem_finRange)]
  constructor
  · rintro ⟨v,hv,ht⟩
    obtain ⟨p,hp,rfl⟩ := (image_iff cs v).mp hv
    exact ⟨p,hp,(probe_weighted cs p).trans ht⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,(image_iff cs _).mpr ⟨p,hp,rfl⟩,(probe_weighted cs p).symm⟩

assert_kernel_only labels_full
assert_kernel_only feature_eval
assert_kernel_only values_iff
assert_kernel_only encoded
assert_kernel_only image_iff
assert_kernel_only finite_iff
assert_kernel_only finiteCheck_iff
assert_kernel_only probe_weighted
assert_kernel_only same_probe_iff
assert_kernel_only recover
assert_kernel_only support_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
