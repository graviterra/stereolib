import TetraStereo.Combinatorics.UniversalMolClarSixPureRay

/-! # Coordinates on the exceptional plane

The two physical generators are the normalized product P
and the unnormalized difference Q−R. Their ordinary spin
supports are disjoint.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Quantum Inertia Matching Support
open scoped Classical ComplexConjugate
noncomputable section

def coordinate (x y : ℂ) : Coeff G.edge :=
  Pi.single P x + Pi.single Q y - Pi.single R y

theorem left (x y : ℂ) : coordinate x y P = x := by
  simp [coordinate,pq,pr]

theorem right (x y : ℂ) : coordinate x y Q = y := by
  simp [coordinate,pq.symm,qr]

theorem negative (x y : ℂ) : coordinate x y R = -y := by
  simp [coordinate,pr.symm,qr.symm]

theorem outside (x y : ℂ) {t : Drawing50} (p : t ≠ P) (q : t ≠ Q) (r : t ≠ R) :
    coordinate x y t = 0 := by simp [coordinate,p,q,r]

theorem coordinate_eq (a : Coeff G.edge) (h : a R = -a Q)
    (z : ∀ t, t ≠ P → t ≠ Q → t ≠ R → a t = 0) : a = coordinate (a P) (a Q) := by
  funext t
  by_cases p : t = P
  · rw [p,left]
  by_cases q : t = Q
  · rw [q,right]
  by_cases r : t = R
  · rw [r,negative,h]
  rw [z _ p q r,outside _ _ p q r]

abbrev State := Bits Idx
def root := Bonds.bond P.val
def branch := Star.residual Q.val R.val
def state (x y : ℂ) := synthesize (coordinate x y)

theorem state_apply (x y : ℂ) (s : State) : state x y s = x * root s + y * branch s := by
  simp only [state,synthesize,coordinate,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true,root,branch,Star.residual]
  ring

theorem state_real {x y : ℂ} (a : conj x = x) (b : conj y = y) :
    RealVec (state x y) := by
  intro s
  simp only [state_apply,root,branch,Star.residual,map_add,map_sub,map_mul,Star.bond_real,a,b]

theorem disjoint (s : State) : root s = 0 ∨ branch s = 0 := by
  by_cases h : Star.accepts P.val s
  · exact .inr (sub_eq_zero.mpr (Circle.collision.eq h))
  exact .inl (Star.bond_off h)

variable {r : ℕ}

def layer (u v : Fin r → ℂ) : Ens State r := fun s i => state (u i) (v i) s

theorem layer_uses (u v : Fin r → ℂ) :
    Uses (layer u v) (fun i => coordinate (u i) (v i)) := fun _ => rfl

theorem layer_drawn (u v : Fin r → ℂ) : Drawn G.edge (layer u v) :=
  ⟨_,layer_uses u v⟩

theorem state_drawn (x y : ℂ) : Drawn G.edge (vector (state x y)) :=
  drawn_target _

theorem circle (u : ℂ) : Circle.psi u =
    state Circle.normalize (Circle.normalize * u) := by
  funext s
  rw [state_apply,Circle.psi,Circle.unscaled,mul_add,←mul_assoc]
  rfl

assert_kernel_only state_real
assert_kernel_only disjoint
assert_kernel_only circle
end
end TetraStereo.Clar.Patch50.Rigidity
