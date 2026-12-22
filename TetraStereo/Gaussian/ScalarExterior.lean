import TetraStereo.Gaussian.ScalarBinary
import TetraStereo.Gaussian.ScalarOccupancy
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Graviterra — the binary action on the eight exterior coordinates

In occupancy order the four blocks are the scalar, a vector, a
covector and the volume. Pair positions are indexed by their missing
coordinate. We spell out the slot representation in the recursive
order used for the stage operator.
-/

noncomputable section
namespace Graviterra.Gaussian.Binary

open Shear
abbrev K := ZMod 2
abbrev Coord := Site → K
abbrev Dual := D →ₗ[K] K

def vec (x : Coord) : D := (x (true,false,false),x (false,true,false),x (false,false,true))

def cov (x : Coord) : Dual where
  toFun y := y.1*x (false,true,true) + y.2.1*x (true,false,true) + y.2.2*x (true,true,false)
  map_add' y z := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' a y := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    ring

def pack (s : K) (v : D) (f : Dual) (t : K) : Coord
  | (false,false,false) => s
  | (true,false,false) => v.1
  | (false,true,false) => v.2.1
  | (false,false,true) => v.2.2
  | (false,true,true) => f p
  | (true,false,true) => f q
  | (true,true,false) => f r
  | (true,true,true) => t

theorem vec_pack (s : K) (v : D) (f : Dual) (t : K) : vec (pack s v f t) = v := rfl
theorem cov_pack (s : K) (v : D) (f : Dual) (t : K) : cov (pack s v f t) = f := by
  apply LinearMap.ext
  intro y
  change y.1 * f p + y.2.1 * f q + y.2.2 * f r = f y
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg f (decompose y)

theorem pack_recover (x : Coord) :
    pack (x (false,false,false)) (vec x) (cov x) (x (true,true,true)) = x := by
  funext i
  rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> simp [pack,vec,cov,p,q,r]

theorem vec_add (x y : Coord) : vec (x+y) = vec x + vec y := rfl
theorem vec_smul (a : K) (x : Coord) : vec (a • x) = a • vec x := rfl
theorem cov_add (x y : Coord) : cov (x+y) = cov x + cov y := by
  apply LinearMap.ext
  intro z
  simp only [cov,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply]
  ring
theorem cov_smul (a : K) (x : Coord) : cov (a • x) = a • cov x := by
  apply LinearMap.ext
  intro z
  simp only [cov,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pack_add (s s' : K) (v v' : D) (f f' : Dual) (t t' : K) :
    pack (s+s') (v+v') (f+f') (t+t') = pack s v f t + pack s' v' f' t' := by
  funext i
  rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> rfl

theorem pack_smul (a s : K) (v : D) (f : Dual) (t : K) :
    pack (a • s) (a • v) (a • f) (a • t) = a • pack s v f t := by
  funext i
  rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> rfl

def act (g : Sym) : Coord →ₗ[K] Coord where
  toFun x := pack (x (false,false,false)) (g (vec x))
    ((cov x).comp g.symm.toLinearMap) (x (true,true,true))
  map_add' x y := by
    simp only [vec_add,cov_add,map_add,Pi.add_apply,LinearMap.add_comp,pack_add]
  map_smul' a x := by
    simp only [vec_smul,cov_smul,map_smul,Pi.smul_apply,LinearMap.smul_comp,pack_smul,
      RingHom.id_apply]

theorem act_mul (g h : Sym) (x : Coord) : act (g*h) x = act g (act h x) := by
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,vec_pack,cov_pack]
  rfl

theorem act_one (x : Coord) : act 1 x = x := pack_recover x

def slot (g : Sym) : Coord →ₗ[K] Coord where
  toFun x i := act g (x ∘ occupancy.symm) (occupancy i)
  map_add' x y := by
    rw [show (x+y) ∘ occupancy.symm = x ∘ occupancy.symm + y ∘ occupancy.symm from rfl,
      map_add]
    rfl
  map_smul' a x := by
    rw [show (a • x) ∘ occupancy.symm = a • (x ∘ occupancy.symm) from rfl,map_smul]
    rfl

theorem slot_mul (g h : Sym) : slot (g*h) = (slot g).comp (slot h) := by
  apply LinearMap.ext
  intro x
  funext i
  change act (g*h) (x ∘ occupancy.symm) (occupancy i) =
    act g ((slot h x) ∘ occupancy.symm) (occupancy i)
  rw [act_mul,show (slot h x) ∘ occupancy.symm = act h (x ∘ occupancy.symm) from by
    funext j
    change act h _ (occupancy (occupancy.symm j)) = _
    rw [Equiv.apply_symm_apply]]

theorem slot_one : slot 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change act 1 (x ∘ occupancy.symm) (occupancy i) = x i
  simp only [act_one,Function.comp_apply,Equiv.symm_apply_apply]

def mat (g : Sym) : Matrix Site Site K := LinearMap.toMatrix' (slot g)

theorem mat_mul (g h : Sym) : mat (g*h) = mat g * mat h := by
  unfold mat
  rw [slot_mul,LinearMap.toMatrix'_comp]

theorem mat_one : mat 1 = 1 := by rw [mat,slot_one,LinearMap.toMatrix'_id]

theorem mat_inv (g : Sym) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul,mul_inv_cancel,mat_one]

#print axioms pack_recover
#print axioms cov_pack
#print axioms act_mul
#print axioms act_one
#print axioms slot_mul
#print axioms mat_mul
#print axioms mat_inv

end Graviterra.Gaussian.Binary
end
