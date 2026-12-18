import TetraStereo.Combinatorics.UniversalMolClarSixSelectRatio

/-! # Two grids of local product tests
-/
namespace TetraStereo.Clar.Six.Selection
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section

def ratio (b : Bool) (s t : ℕ) : ℂ := s + if b then Complex.I * t else 0

def Local (b : Bool) (M : Obs Bool) := ∃ s t : ℕ, M = cell (ratio b s t)

theorem basic (b : Bool) (s : ℕ) : Span (Local b) (cell s) :=
  .atom ⟨s,0,by simp [ratio]⟩

theorem diagonal (b : Bool) : Span (Local b) (single true true) := by
  have h : single true true = scaled 2⁻¹
      (cell 2 + cell 0 + scaled (-2) (cell 1)) := by
    funext x y
    cases x <;> cases y <;> norm_num [single,scaled,cell,Physical.projector,localRow,map_ofNat]
  rw [h]
  simpa using (Span.smul 2⁻¹ ((Span.add (basic b 2) (basic b 0)).add
    (.smul (-2) (basic b 1))))

theorem symmetric (b : Bool) {M : Obs Bool} (h : Quantum.Sym M) : Span (Local b) M := by
  have e : M =
      scaled (M false false - M false true) (cell 0) + scaled (M false true) (cell 1) +
      scaled (M true true - M false true) (single true true) := by
    funext x y
    cases x <;> cases y <;>
      simp [cell,localRow,scaled,Physical.projector,single,h.symm]
  rw [e]
  exact .add (.add (.smul _ (by simpa using basic b 0))
    (.smul _ (by simpa using basic b 1))) (.smul _ (diagonal b))

theorem unrestricted (M : Obs Bool) : Span (Local true) M := by
  let d := (M true false - M false true) * Complex.I / 2
  let A := M + scaled (-d) (cell Complex.I)
  have k : Quantum.Sym A := by
    simp [Quantum.Sym,A,d,cell,localRow,scaled,Physical.projector]
    ring_nf
    simp [Complex.I_sq]
    ring
  have e : M = A + scaled d (cell Complex.I) := by
    funext x y
    simp only [A,scaled,Pi.add_apply]
    ring
  rw [e]
  exact .add (symmetric _ k) (.smul _ (.atom ⟨0,1,by simp [ratio]⟩))

variable {I : Type*} [Fintype I] [DecidableEq I] {D E : Obs (Bits I)}

def ratios (b : Bool) (x : Sites I × Bool → ℕ) (i : Sites I) :=
  ratio b (x (i,false)) (x (i,true))

def Together (b : Bool) (D E : Obs (Bits I)) :=
  ∀ t, pair D (tens (cell ∘ ratios b t)) = pair E (tens (cell ∘ ratios b t))

theorem Together.lift {b : Bool} (h : Together b D E) (M : Sites I → Obs Bool)
    (g : ∀ i, Span (Local b) (M i)) : pair D (tens M) = pair E (tens M) := by
  apply Span.equal (tens_span M (P := fun _ => Local b) g)
  rintro _ ⟨v,a,rfl⟩
  unfold Local at a
  choose s t eq using a
  let x := fun i : Sites I × Bool => if i.2 then t i.1 else s i.1
  rw [show v = cell ∘ ratios b x from funext eq]
  exact h _

theorem Together.all (h : Together true D E) : D = E := by
  funext x y
  simpa only [tens_single,pair_single] using h.lift
    (fun i => single (x i) (y i)) (fun _ => unrestricted _)

theorem Together.products {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}
    (h : Together false (Inertia.gram A) (Inertia.gram B)) : Six.Products A B :=
  fun M e => h.lift M (fun i => symmetric _ (e i))

assert_kernel_only Together.all
assert_kernel_only Together.products
end
end TetraStereo.Clar.Six.Selection
