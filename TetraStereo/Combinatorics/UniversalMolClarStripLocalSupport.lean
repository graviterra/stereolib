import TetraStereo.Combinatorics.UniversalMolClarStripLocalThreshold

/-! # Exact support on a straight component

Every local matching permitted by the active bonds occurs as the
restriction of a supported matching. The number of distinct local
restrictions is exactly two plus the number of active internal
bonds. These assertions concern one component at a time and require
no independence of different projections of the support.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Finset (Perm I)}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)} {Z W T V : Perm I}

def traces (a : Chart E) (A : Finset (Perm I)) (S : Finset (Face B)) :=
  A.image (traceOn a S)

theorem trace_eq_iff : traceOn a S T = traceOn a S V ↔
    ∀ r, Sum.inr r ∈ sites a S → T r = V r := by
  constructor
  · intro h r m
    simpa [traceOn,m] using congrFun h r
  intro h
  funext r
  by_cases m : Sum.inr r ∈ sites a S
  · simp [traceOn,m,h r m]
  simp [traceOn,m]

variable (ok : ∀ Q ∈ A, Allowed E Q)
include ok

theorem supported {a : Chart E} {S : Finset (Face B)} (m : T ∈ A) :
    LocalChoice a A S T := ⟨ok _ m,fun _ _ => ⟨T,m,rfl⟩⟩

variable (H : Region a Z W S) (G : Solid a B) (C : Chain a A S)
include H G C

theorem Region.full (t : LocalChoice a A S T) : traceOn a S T ∈ traces a A S := by
  obtain ⟨_,axisLine⟩ := C.segment.aligned
  obtain ⟨b,o,F⟩ := axisLine.gates G C.segment.nonempty
  obtain ⟨x,p⟩ := H.profile G C t
  obtain ⟨e,m,h⟩ := p.select H G C F t
  obtain ⟨place,⟨V,v,u⟩,_⟩ := F.marked C m
  obtain ⟨_,q⟩ := H.profile G C (supported ok v)
  exact mem_image.mpr ⟨V,v,p.common H G C axisLine F q place h u |>.symm⟩

theorem Region.count :
    (traces a A S).card = 2 + (internalBonds a A S).card := by
  obtain ⟨_,axisLine⟩ := C.segment.aligned
  obtain ⟨b,o,F⟩ := axisLine.gates G C.segment.nonempty
  choose pick present use using fun e (m : e ∈ marks a A S b o) => (F.marked C m).2.1
  rw [Nat.add_comm,← F.card A]
  symm
  refine card_bij (fun e m => traceOn a S (pick e m))
    (fun e m => mem_image_of_mem _ (present e m)) ?_ ?_
  · intro e m j n same
    obtain ⟨x,p⟩ := H.profile G C (supported ok (present e m))
    have h := trace_eq_iff.mp same (R j) (F.marked C n).2.2
    exact p.unique H G C axisLine F (F.marked C m).1 (F.marked C n).1
      (use e m) (h.trans (use j n))
  intro v hv
  obtain ⟨T,t,rfl⟩ := mem_image.mp hv
  obtain ⟨x,p⟩ := H.profile G C (supported ok t)
  obtain ⟨e,m,h⟩ := p.select H G C F (supported ok t)
  obtain ⟨y,q⟩ := H.profile G C (supported ok (present e m))
  exact ⟨e,m,p.common H G C axisLine F q (F.marked C m).1 h (use e m) |>.symm⟩

omit H G C ok
variable {n : ℕ} {U : Fin n → Finset (Sites I)} {P : Perm I} {J : Fin n → Finset (Face B)}

theorem Active.local_support (D : Active a A P U J) (G : Solid a B) (ok : ∀ Q ∈ A, Allowed E Q) (i : Fin n) :
    (traces a A (J i)).card = 2 + (internalBonds a A (J i)).card ∧
    ∀ T, LocalChoice a A (J i) T → ∃ V ∈ A, ∀ r, Sum.inr r ∈ sites a (J i) → V r = T r := by
  obtain ⟨_,_,F⟩ := D.simultaneous
  refine ⟨(F.reg i).count ok G (D.chain i),?_⟩
  intro T t
  obtain ⟨V,v,e⟩ := mem_image.mp ((F.reg i).full ok G (D.chain i) t)
  exact ⟨V,v,trace_eq_iff.mp e⟩

assert_kernel_only Active.local_support
end
end TetraStereo.Clar.Hex.Strip
