import TetraStereo.Gaussian.QuantPolynomial
import TetraStereo.Gaussian.ScalarPacking

/-!
# Graviterra — packing many polynomial sections into one label

The chain lengths, summands and linear coefficients may all differ.
The label is defined independently of the hidden scalar. Its response
uses h copies of the scalar and equals the sum of the evaluated sections.
No independence is needed for this equality of sets.
-/

noncomputable section
namespace Graviterra.QuantSection
open ScalarPacking QuantPolynomial Function

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] {h : ℕ}
  {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  {d : I → ℕ}
  (enc : ((i : I) → Fin (d i) → E i) →ₗ[K] (Fin h → W))
  (P : (i : I) → Fin (d i + 1) → E i →ₗ[K] V)

def chains : Submodule K (V × (Fin h → W) × (Fin h → W)) where
  carrier := {p | ∃ z : (i : I) → Fin (d i + 1) → E i,
    (∑ i, ∑ j, P i j (z i j)) = p.1 ∧
    enc (fun i j => z i j.castSucc) = p.2.1 ∧
    enc (fun i j => z i j.succ) = p.2.2}
  zero_mem' := ⟨0, by simp, map_zero enc, map_zero enc⟩
  add_mem' := by
    rintro x y ⟨z,hz,ha,hb⟩ ⟨w,hw,hc,hd⟩
    refine ⟨z+w,?_,?_,?_⟩
    · simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hz, hw, Prod.fst_add]
    · exact (map_add enc (fun i j => z i j.castSucc) (fun i j => w i j.castSucc)).trans
        (congrArg₂ (· + ·) ha hc)
    · exact (map_add enc (fun i j => z i j.succ) (fun i j => w i j.succ)).trans
        (congrArg₂ (· + ·) hb hd)
  smul_mem' := by
    rintro c x ⟨z,hz,ha,hb⟩
    refine ⟨c • z,?_,?_,?_⟩
    · simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, hz, Prod.smul_fst]
    · exact (map_smul enc c (fun i j => z i j.castSucc)).trans (congrArg (c • ·) ha)
    · exact (map_smul enc c (fun i j => z i j.succ)).trans (congrArg (c • ·) hb)

theorem pack_sections (inj : Injective enc) (t : K) :
    response (chains enc P) t =
      Set.range (fun v : (i : I) → E i => ∑ i, ∑ j : Fin (d i + 1), t ^ (j : ℕ) • P i j (v i)) := by
  ext x
  constructor
  · rintro ⟨e,z,hz,ha,hb⟩
    change enc (fun i j => z i j.succ) = t • e at hb
    change enc (fun i j => z i j.castSucc) = e at ha
    rw [← ha, ← map_smul] at hb
    have eq := inj hb
    have pow (i : I) : z i = powers t (z i 0) :=
      (decode (d := d i) (LinearMap.id : Module.End K (Fin (d i) → E i))
        t injective_id (z i)).mp (fun j => congrFun (congrFun eq i) j)
    refine ⟨fun i => z i 0, ?_⟩
    refine Eq.trans ?_ (show (∑ i, ∑ j, P i j (z i j)) = x from hz)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_smul]
    exact congrArg (P i j) (congrFun (pow i) j).symm
  · rintro ⟨v,rfl⟩
    let z (i : I) : Fin (d i + 1) → E i := powers t (v i)
    refine ⟨enc (fun i j => z i j.castSucc), z, ?_, rfl, ?_⟩
    · simp only [z, powers, map_smul]
    · have eq : (fun (i : I) (j : Fin (d i)) => z i j.succ) =
          t • (fun (i : I) (j : Fin (d i)) => z i j.castSucc) := by
        funext i j
        simp only [Pi.smul_apply, z, powers, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_smul]
      rw [eq, map_smul]

/-- One old summand of each degree through n. A joint encoder may use
arbitrary coordinates of the h copies of the unary space. -/
structure Block (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (h n : ℕ) where
  part : Fin (n+1) → Submodule K V
  coeff : (i : Fin (n+1)) → Fin (i.val+1) → part i →ₗ[K] V
  code : ((i : Fin (n+1)) → Fin i.val → part i) →ₗ[K] (Fin h → W)
  inj : Injective code

variable {n : ℕ} (B : Block K V W h n)

def Block.label := chains (d := Fin.val) B.code B.coeff

def Block.values (t : K) := Set.range (fun v : (i : Fin (n+1)) → B.part i =>
  ∑ i, ∑ j : Fin (i.val+1), t ^ (j : ℕ) • B.coeff i j (v i))

theorem Block.response_eq (t : K) :
    response B.label t = B.values t :=
  pack_sections (d := Fin.val) B.code B.coeff B.inj t

#print axioms chains
#print axioms pack_sections
#print axioms Block.response_eq

end Graviterra.QuantSection
end
