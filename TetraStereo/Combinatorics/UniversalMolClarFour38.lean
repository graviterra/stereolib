import TetraStereo.Combinatorics.UniversalMolClarCornerBound
import TetraStereo.Combinatorics.UniversalMolClarSplit38

/-! # Two disjoint conjugate pairs on 38 sites

The two alternatives refer to calibrated probabilities. All competitors
in the matching span are included, with no condition on the support.
-/
namespace TetraStereo.Clar.Patch38
open Matching Columns Finset MvPolynomial
open scoped Classical
noncomputable section
abbrev Form := Poly (Sites Idx)
variable {x : Bits Idx} {f g h : Form} {a b : Coeff G.edge}

def quartet (f g : Form) : Finset Form := {f,bar f,g,bar g}

structure Four (x : Bits Idx) (f g : Form) : Prop where
  size : (quartet f g).card = 4
  diff : normSq f ≠ normSq g
  one : ZList G.edge x f (quartet f g)
  first : ∀ k, (Based (pt x) k ∧ Thin k ∧ BornEq k f) ↔ k = f ∨ k = bar f
  second : ∀ k, (Based (pt x) k ∧ Thin k ∧ BornEq k g) ↔ k = g ∨ k = bar g

theorem quartet_size (ne : normSq f ≠ normSq g) (nf : bar f ≠ f) (ng : bar g ≠ g) :
    (quartet f g).card = 4 := by
  have e : f ≠ g := fun k => ne (congrArg _ k)
  have u : f ≠ bar g := fun k => ne (by rw [k,normBar])
  have v : bar f ≠ g := fun k => ne (by rw [←k,normBar])
  have w : bar f ≠ bar g := fun k => ne (by rw [←normBar f,k,normBar])
  simp [quartet,ne_comm.mp nf,ne_comm.mp ng,e,u,v,w]

theorem Gap.pair (h : Gap a b) (ba : Based (pt x) (wave a)) (k : Form) :
    (Based (pt x) k ∧ Thin k ∧ BornEq k (wave a)) ↔ k = wave a ∨ k = bar (wave a) := by
  have t := Columns.thin (wave_in a)
  constructor
  · rintro ⟨u,w,e⟩
    exact h.unique ba u ((u.full ba w t).mp e)
  rintro (rfl|rfl)
  · exact ⟨ba,t,fun _ _ _ _ _ => rfl⟩
  have tb := Columns.thin (wave_in a).conjugate
  exact ⟨ba.conjugate,tb,(ba.conjugate.full ba tb t).mpr (normBar _)⟩

theorem Gap.four (h : Gap a b) (ba : Based (pt x) (wave a)) (bb : Based (pt x) (wave b)) :
    Four x (wave a) (wave b) := by
  refine ⟨quartet_size h.varies h.nonreal h.flip.nonreal,h.varies,?_,h.pair ba,h.flip.pair bb⟩
  have e := (Matching.equal_iff ba bb).mp h.equal
  intro k
  simp only [quartet,mem_insert,mem_singleton]
  rw [←or_assoc,←or_assoc]
  constructor
  · rintro (((rfl|rfl)|rfl)|rfl)
    · exact ⟨ba,wave_in a,fun _ => rfl⟩
    · have j := (h.pair ba _).mpr (.inr rfl)
      exact ⟨ba.conjugate,(wave_in a).conjugate,j.2.2.corners⟩
    · exact ⟨bb,wave_in b,e.flip⟩
    · have j := (h.flip.pair bb _).mpr (.inr rfl)
      exact ⟨bb.conjugate,(wave_in b).conjugate,j.2.2.corners.link e.flip⟩
  rintro ⟨bk,m,hk⟩
  obtain ⟨t,rfl⟩ := m.synth
  rcases h.two ((Matching.equal_iff ba bk).mpr hk.flip) with d|d
  · exact .inl (.inl (h.unique ba bk d.symm))
  exact (h.flip.unique bb bk d.symm).elim (fun eq => .inl (.inr eq)) Or.inr

theorem classify (u : Based (pt x) f) (m : BondSpace G.edge f) :
    (∀ g, Based (pt x) g → BondSpace G.edge g → SameCorners g f → BornEq g f) ∨
    ∃ g, Four x f g := by
  by_cases h : ∀ g, Based (pt x) g → BondSpace G.edge g → SameCorners g f → BornEq g f
  · exact .inl h
  push_neg at h
  obtain ⟨g,v,n,e,ne⟩ := h
  obtain ⟨a,rfl⟩ := m.synth
  obtain ⟨b,rfl⟩ := n.synth
  have gap : Gap a b := ⟨(Matching.equal_iff u v).mpr e.flip,fun k =>
      ne ((v.full u (Columns.thin n) (Columns.thin m)).mpr (Eq.symm k))⟩
  exact .inr ⟨_,gap.four u v⟩

assert_kernel_only Gap.four
assert_kernel_only classify
end
end TetraStereo.Clar.Patch38
