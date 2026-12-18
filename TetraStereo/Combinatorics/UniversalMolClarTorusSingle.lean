import TetraStereo.Combinatorics.UniversalMolClarTorusTopology

/-! # The original nonuniform fifty-site circle

On one block the phase coordinate is the sole free parameter. In the
physical basis it is exactly the unit phase multiplying Q minus R in
the normalized fifty-site experiment.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)

def last : Label 1 := fun _ => true
theorem last_ne : last ≠ origin 1 := fun e => Bool.noConfusion (congrFun e 0)
def finalLabel : Free 1 := ⟨last,last_ne⟩

theorem one_label (s : Label 1) : s = origin 1 ∨ s = last := by
  have e (j : Fin 1) : s j = s 0 := congrArg s (Subsingleton.elim _ _)
  cases p : s 0
  · exact .inl (funext fun j => (e j).trans p)
  · exact .inr (funext fun j => (e j).trans p)

theorem one_free (s : Free 1) : s = finalLabel :=
  Subtype.ext ((one_label s.val).resolve_left s.property)

theorem label_sum {T : Type*} [AddCommMonoid T] (f : Label 1 → T) :
    ∑ s, f s = f last + f (origin 1) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm,Fintype.sum_bool]
  rfl

def oneWeight (s : Label 1) : ℂ :=
  if s 0 then Circle.normalize / unitV else Circle.normalize

theorem one_left : oneWeight (origin 1) = Circle.normalize := rfl
theorem one_right : oneWeight last = Circle.normalize / unitV := rfl

theorem one_target (s : Label 1) : Complex.normSq (oneWeight s) =
    if s 0 then 15/23 else 8/23 := by
  unfold oneWeight
  split <;> norm_num [map_div₀,Circle.normalize_norm,norm_unitV]

theorem target_ne (s : Label 1) : oneWeight s ≠ 0 := by
  intro n
  have q := one_target s
  rw [n] at q
  split at q <;> norm_num at q

theorem single_amplitude (u : Phase) (x : State 1) :
    superpose (phased oneWeight (fun _ => u)) x = Circle.psi u.val (slice x 0) := by
  rw [superpose_apply,label_sum,phased_origin,phased,dif_neg last_ne,one_left,one_right,
    code,code,Fintype.prod_unique,Fintype.prod_unique]
  change u.val * (Circle.normalize / unitV) * (unitV *
    (Circle.draw Circle.Q Circle.valid.2.1 (slice x 0) -
      Circle.draw Circle.R Circle.valid.2.2 (slice x 0))) +
    Circle.normalize * Circle.draw Circle.P Circle.valid.1 (slice x 0) = _
  rw [Circle.psi,Circle.unscaled,← mul_assoc, mul_assoc u.val,
    div_mul_cancel₀ _ unitV_ne]
  ring

theorem one_amplitude (x : State 1) : superpose oneWeight x = Circle.psi 1 (slice x 0) := by
  let u : Phase := ⟨1,by simp⟩
  have e : phased oneWeight (fun _ => u) = oneWeight := by
    funext s
    unfold phased
    split
    · rfl
    · exact one_mul _
  exact (congrFun (congrArg superpose e.symm) x).trans (single_amplitude u x)

def onePhase : Phase ≃ₜ Parameters 1 where
  toFun a _ := a
  invFun u := u finalLabel
  left_inv _ := rfl
  right_inv u := funext fun s => congrArg u (one_free s).symm
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply _

def singleCircle : Phase ≃ₜ pureSet oneWeight := onePhase.trans (torus target_ne)

theorem singleCircle_apply (u : Phase) : (singleCircle u).val =
    density (vector (fun x : State 1 => Circle.psi u.val (slice x 0))) := by
  change density (vector (superpose (phased oneWeight (fun _ => u)))) = _
  rw [show superpose (phased oneWeight (fun _ => u)) =
    (fun x : State 1 => Circle.psi u.val (slice x 0)) from funext (single_amplitude u)]

theorem single_diagonal (s : Label 1) : diagonal (vector oneWeight) s =
    if s 0 then (15/23:ℂ) else 8/23 := by
  rw [diagonal,density_apply,Support.row_mass]
  simp only [vector,Fintype.sum_unique,one_target]
  split <;> norm_num

assert_kernel_only one_amplitude
assert_kernel_only singleCircle
assert_kernel_only singleCircle_apply
assert_kernel_only single_diagonal
end
end TetraStereo.Clar.Torus
