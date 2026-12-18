import TetraStereo.Combinatorics.UniversalMolClarPhysicalAudit50

/-! # The same seven-comparison bound for complete pair tomography

After conjugation averaging, the seven pure comparisons become
real matrices with at most two columns on each side. They defeat
all complex joint effects on each failing pair simultaneously.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50
open scoped Classical
noncomputable section

def Unseen {r s : ℕ} (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s) (i j : Site) :=
  ∀ z N, read A (Probe.slice i j z N) = read B (Probe.slice i j z N)

theorem Unseen.joint {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}
    {i j : Site} (d : Unseen A B i j) (h : i ≠ j) : Probe.Joint A B i j := by
  intro x
  obtain ⟨⟨z,u⟩,rfl⟩ := (Probe.assemble h).surjective x
  have p := Probe.ordinary h (z,u)
  rw [←p]
  exact d _ _

def realFirst (t : Fin 7) := Ranks.realPart (first t)
def realSecond (t : Fin 7) := Ranks.realPart (second t)

theorem comparison (t : Fin 7) :
    Distinct (realFirst t) (realSecond t) ∧ Ranks.RealDensity (realFirst t) ∧ Ranks.RealDensity (realSecond t) := by
  obtain ⟨a,ma,b,mb,e,n⟩ := different t
  refine ⟨⟨Probe.shadow a,(Probe.shadow_mass _).trans ma,
    Probe.shadow b,(Probe.shadow_mass _).trans mb,Probe.shadow_same e,?_⟩,
    Ranks.real_realPart _,Ranks.real_realPart _⟩
  intro same
  exact n fun x z => (Probe.shadow_tables _ x z).symm.trans
    ((same x z).trans (Probe.shadow_tables _ x z))

variable {T : Type*} {r s : T → ℕ}
  {A : (t : T) → Ens (Bits Idx) (r t)} {B : (t : T) → Ens (Bits Idx) (s t)}

def JointAudit (A : (t : T) → Ens (Bits Idx) (r t)) (B : (t : T) → Ens (Bits Idx) (s t)) :=
  ∀ i j, i ≠ j → ¬Probe.Comprehensive G.edge (fun _ : Unit => i) (fun _ => j) →
    ∃ t, Distinct (A t) (B t) ∧ Unseen (A t) (B t) i j

theorem joint_audit : JointAudit realFirst realSecond := by
  intro i j h u
  obtain ⟨t,⟨a,_,b,_,e,_⟩,d⟩ := pure_audit i j h (mt (Probe.single_pair h).mpr u)
  exact ⟨t,(comparison t).1,Probe.conditional h a b e d⟩

theorem JointAudit.lower [Fintype T] (d : JointAudit A B) : 7 ≤ Fintype.card T := by
  apply audit_lower (A := A) (B := B)
  intro i j h u
  obtain ⟨t,a,p⟩ := d i j h (mt (Probe.single_pair h).mp u)
  exact ⟨t,a,p.joint h⟩

theorem joint_minimum :
    IsLeast {n : ℕ | ∃ (r s : Fin n → ℕ) (A : (t : Fin n) → Ens (Bits Idx) (r t))
      (B : (t : Fin n) → Ens (Bits Idx) (s t)), JointAudit A B} 7 := by
  refine ⟨⟨_,_,realFirst,realSecond,joint_audit⟩,?_⟩
  rintro n ⟨_,_,A,B,d⟩
  simpa using d.lower

assert_kernel_only comparison
assert_kernel_only joint_audit
assert_kernel_only joint_minimum
end
end TetraStereo.Clar.Physical.Tile
