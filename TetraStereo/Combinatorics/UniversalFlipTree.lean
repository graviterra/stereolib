import TetraStereo.Combinatorics.UniversalFlipLiftFace
import TetraStereo.Combinatorics.UniversalFlipJoint
import TetraStereo.Combinatorics.UniversalFlipSchedule

/-!
# Gluing tetrahedra along moving triangular faces

A root uses four labels. A graft introduces one unused label above
three labels from any earlier tetrahedron. The list is in reverse
construction order. Only faces used for a graft must be noncollinear.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Tree

open HexagonStrip Set
open scoped unitInterval
noncomputable section

abbrev Block (A : Type) := Fin 4 → A
abbrev State (A : Type) := A → V

variable {A : Type} {B : List (Block A)} {e : Block A}

def read (p : State A) (e : Block A) : Table := lengths (p ∘ e)
def volume (p : State A) (e : Block A) : ℝ := orient (p ∘ e)

def Regular (B : List (Block A)) (p : State A) : Prop :=
  ∀ f ∈ B.dropLast, 0 < area (p ∘ f)

structure Graft (e : Block A) (B : List (Block A)) : Prop where
  fresh : ∀ f ∈ B, ∀ i, f i ≠ e 3
  face : ∃ f ∈ B, ∃ u : Fin 3 → Fin 4, ∀ i, e i.castSucc = f (u i)

inductive Built : List (Block A) → Prop
  | root (f : Block A) (inj : Function.Injective f) : Built [f]
  | graft {f : Block A} {tail : List (Block A)} :
      Built tail → Graft f tail → Built (f :: tail)

theorem Graft.regular (g : Graft e B) {p : State A} (reg : Regular (e::B) p) :
    0 < area (p ∘ e) ∧ Regular B p := by
  have ne : B ≠ [] := by
    obtain ⟨f,hf,_⟩ := g.face
    exact List.ne_nil_of_mem hf
  unfold Regular at *
  rw [List.dropLast_cons_of_ne_nil ne] at reg
  exact ⟨reg _ List.mem_cons_self,fun f h => reg _ (List.mem_cons_of_mem _ h)⟩

theorem area_of_eq {p q : Pose} (h : lengths p = lengths q) (hp : 0 < area p) :
    0 < area q :=
  area_blend (Set.left_mem_Icc.mpr zero_le_one) hp hp (by rw [blend_zero,h])

theorem orient_sq {p q : Pose} (h : lengths p = lengths q) : orient p ^ 2 = orient q ^ 2 := by
  rw [orient,orient,← UniversalStereo.Shape.gramOf_det,← UniversalStereo.Shape.gramOf_det]
  exact congrArg (fun s => (UniversalStereo.Shape.gramOf s).det) h

variable [DecidableEq A]

def paste (e : Block A) (p : Pose) (q : State A) : State A :=
  Function.update q (e 3) (mount p (q ∘ e))

theorem Graft.old (g : Graft e B) (p : Pose) (q : State A) {f : Block A} (hf : f ∈ B) :
    paste e p q ∘ f = q ∘ f := by
  funext i
  simp [paste,g.fresh f hf i]

theorem Graft.tip (g : Graft e B) (p : Pose) (q : State A) :
    paste e p q ∘ e = Function.update (q ∘ e) 3 (mount p (q ∘ e)) := by
  obtain ⟨f,hf,u,hu⟩ := g.face
  have old (i : Fin 3) : e i.castSucc ≠ e 3 := hu i ▸ g.fresh f hf (u i)
  have a : e 0 ≠ e 3 := old 0
  have b : e 1 ≠ e 3 := old 1
  have c : e 2 ≠ e 3 := old 2
  funext i
  fin_cases i <;> simp [paste,a,b,c]

theorem paste_self (e : Block A) (q : State A) (h : 0 < area (q ∘ e)) :
    paste e (q ∘ e) q = q := by simp [paste,mount_self _ h]

theorem paste_cont (e : Block A) {p : I → Pose} {q : I → State A}
    (cp : Continuous p) (cq : Continuous q) (a : ∀ t, 0 < area (p t)) :
    Continuous fun t => paste e (p t) (q t) := by
  have cc : Continuous (fun t => q t ∘ e) :=
    continuous_pi fun i => (continuous_apply (e i)).comp cq
  apply continuous_pi
  intro i
  by_cases eq : i = e 3
  · subst i
    simpa [paste] using mount_cont cp cc a
  simpa [paste,eq,Function.comp_def] using (continuous_apply i).comp cq

/-- Pairwise consistency of the local data on each shared face. -/
def Consistent (B : List (Block A)) (d : Block A → Table) : Prop :=
  ∀ e ∈ B, ∀ f ∈ B, ∀ i j k l, e i = f k → e j = f l → d e i j = d f k l

omit [DecidableEq A] in
theorem physical (B : List (Block A)) (q : State A) : Consistent B (read q) := by
  intro e _ f _ i j k l h z
  simp [read,lengths,h,z]

omit [DecidableEq A] in
theorem physical_blend (B : List (Block A)) (p q : State A) (t : ℝ) :
    Consistent B (fun f => blend (read p f) (read q f) t) := by
  intro e he f hf i j k l h z
  simp only [blend,physical B p e he f hf i j k l h z,physical B q e he f hf i j k l h z]

theorem Graft.spec (g : Graft e B) {d : Block A → Table} (agree : Consistent (e::B) d)
    {p : Pose} {q : State A} (ap : 0 < area p) (hp : lengths p = d e)
    (hq : ∀ f ∈ B, read q f = d f) :
    read (paste e p q) e = d e ∧ volume (paste e p q) e = orient p := by
  obtain ⟨f,hf,u,hu⟩ := g.face
  have eq (i j : Fin 3) : lengths p i.castSucc j.castSucc =
      lengths (q ∘ e) i.castSucc j.castSucc := by
    rw [hp,agree e List.mem_cons_self f (List.mem_cons_of_mem _ hf) _ _ _ _ (hu i) (hu j),
      ← hq f hf]
    simp [read,lengths,hu]
  unfold read volume
  rw [g.tip]
  exact ⟨(mount_spec _ _ eq ap).1.trans hp,(mount_spec _ _ eq ap).2⟩

assert_kernel_only paste_cont
assert_kernel_only Graft.spec
end
end TetraStereo.Combinatorics.Universal.Flip.Tree
