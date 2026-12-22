import TetraStereo.Gaussian.PrimaryCompanion

/-!
# Graviterra — solution chains of polynomial companion pencils

A solution tuple is stable under its companion shift. Every coordinate
is therefore a possible first coordinate. For two coprime polynomials
p and q, the q-pencil on copies of the p-readout space can produce an
arbitrary last entry in its J-image with every earlier entry zero. The
construction uses Bézout on a single cyclic chain.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Companion

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {p q : K[X]} {n m : ℕ}

abbrev Vec (n : ℕ) (V : Type*) := Fin (n+1) → V

def box (V₀ : Submodule K V) (n : ℕ) : Submodule K (Vec n V) :=
  Submodule.pi Set.univ fun _ => V₀

theorem mem_box {V₀ : Submodule K V} {x : Vec n V} :
    x ∈ box V₀ n ↔ ∀ i, x i ∈ V₀ := by simp [box,Submodule.mem_pi]

theorem box_mono {U V₀ : Submodule K V} (h : U ≤ V₀) (n : ℕ) : box U n ≤ box V₀ n :=
  fun _ hx => mem_box.mpr (fun i => h (mem_box.mp hx i))

def diag (A : V →ₗ[K] W) (n : ℕ) : Vec n V →ₗ[K] Vec n W :=
  LinearMap.pi fun i => A.comp (LinearMap.proj i)

theorem diag_apply (A : V →ₗ[K] W) (x : Vec n V) (i : Fin (n+1)) : diag A n x i = A (x i) :=
  rfl

theorem diag_shift (A : V →ₗ[K] W) (p : K[X]) (x : Vec n V) :
    diag A n (shift p n x) = shift p n (diag A n x) := by
  funext i
  by_cases hi : i.val < n
  · rw [diag_apply, shift_early _ _ _ hi, shift_early _ _ _ hi, diag_apply]
  have e : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e, diag_apply,shift_last,shift_last]
  simp only [map_neg,map_sum,map_smul,diag_apply]

theorem shift_in {U : Submodule K V} {x : Vec n V} (hx : x ∈ box U n) (p : K[X]) :
    shift p n x ∈ box U n := by
  apply mem_box.mpr
  intro i
  by_cases hi : i.val < n
  · rw [shift_early _ _ _ hi]
    exact mem_box.mp hx _
  have e : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e, shift_last]
  exact U.neg_mem (U.sum_mem (fun j _ => U.smul_mem _ (mem_box.mp hx j)))

theorem iterate (p : K[X]) (x : Vec n V) (k : ℕ) (h : k < n+1) :
    (shift p n ^ k) x 0 = x ⟨k,h⟩ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih _ (by omega), shift_early _ _ _ (by simp; omega)]

theorem annihilate_zero (hp : p.Monic) (hd : p.natDegree = n+1) (x : Vec n V) :
    aeval (shift p n) p x 0 = 0 := by
  rw [eval_monic (shift (V := V) p n) hp hd x, Pi.add_apply, Finset.sum_apply]
  have e (i : Fin (n+1)) : (shift p n ^ i.val) x 0 = x i :=
    iterate _ _ _ i.isLt
  simp only [Pi.smul_apply,e]
  rw [pow_succ,Module.End.mul_apply,iterate _ _ _ (by omega)]
  change _ + shift p n x (Fin.last n) = 0
  rw [shift_last,add_neg_cancel]

variable (A J : V →ₗ[K] W)

def pencil (p : K[X]) (n : ℕ) : Vec n V →ₗ[K] Vec n W :=
  diag A n - (diag J n).comp (shift p n)

def part (U : Submodule K V) (p : K[X]) (n : ℕ) :=
  box U n ⊓ ker (pencil A J p n)

def first (U : Submodule K V) (p : K[X]) (n : ℕ) :=
  (part A J U p n).map (LinearMap.proj 0)

variable {A J} {U Z : Submodule K V} {x : Vec n V}

theorem equation (h : x ∈ part A J U p n) :
    diag A n x = diag J n (shift p n x) :=
  sub_eq_zero.mp (mem_ker.mp h.2)

theorem row (h : x ∈ part A J U p n) (i : Fin (n+1)) :
    A (x i) = J (shift p n x i) :=
  congrFun (equation h) i

theorem stable (h : x ∈ part A J U p n) : shift p n x ∈ part A J U p n := by
  refine ⟨shift_in h.1 p, mem_ker.mpr ?_⟩
  rw [pencil,sub_apply,comp_apply,diag_shift,diag_shift,equation h,sub_self]

theorem powers (h : x ∈ part A J U p n) (k : ℕ) :
    (shift p n ^ k) x ∈ part A J U p n := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',Module.End.mul_apply]; exact stable ih

theorem polynomial (h : x ∈ part A J U p n) (r : K[X]) :
    aeval (shift p n) r x ∈ part A J U p n := by
  rw [aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (powers h k))

theorem part_first (h : x ∈ part A J U p n) (i : Fin (n+1)) :
    x i ∈ first A J U p n :=
  ⟨_,powers h i.val,iterate _ _ _ i.isLt⟩

theorem first_le : first A J U p n ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_box.mp hx.1 0

theorem closed : (first A J U p n).map A ≤ (first A J U p n).map J := by
  rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,part_first (stable hx) 0,(row hx 0).symm⟩

theorem inverse_first (hp : p.Monic) (hd : p.natDegree = n+1)
    (pq : IsCoprime p q) (h : x ∈ part A J U p n) :
    ∃ y ∈ part A J U p n, aeval (shift p n) q y 0 = x 0 := by
  obtain ⟨a,b,e⟩ := pq
  refine ⟨_, polynomial h b, ?_⟩
  have t := congrArg (fun r : K[X] => aeval (shift p n) r x 0) e
  dsimp only at t
  rw [mul_comm a p,mul_comm b q,map_add,map_mul,map_mul,map_one,add_apply,
    Pi.add_apply,Module.End.mul_apply,Module.End.mul_apply,annihilate_zero hp hd,
    zero_add,Module.End.one_apply] at t
  exact t

theorem pencil_entry (A J : V →ₗ[K] W) (p : K[X]) (x : Vec n V) (i : Fin (n+1)) :
    pencil A J p n x i = A (x i) - J (shift p n x i) := rfl

theorem last_entry (hq : q.Monic) (he : q.natDegree = m+1)
    (h : x ∈ part A J U p n) :
    pencil A J q m (fun i => (shift p n ^ i.val) x 0) (Fin.last m) =
      J (aeval (shift p n) q x 0) := by
  rw [pencil_entry,shift_last,eval_monic (shift (V := V) p n) hq he x,Pi.add_apply,Finset.sum_apply]
  simp only [Fin.val_last,Pi.smul_apply]
  rw [row (powers h m) 0,map_neg,sub_neg_eq_add,pow_succ',Module.End.mul_apply,map_add,add_comm]

/-- The only possible nonzero output is its last row. -/
def Last (A J : V →ₗ[K] W) (Z : Submodule K V) (q : K[X]) (m : ℕ) (w : W) : Prop :=
  ∃ z ∈ box Z m,
    (∀ i : Fin (m+1), i.val < m → pencil A J q m z i = 0) ∧
    pencil A J q m z (Fin.last m) = w

theorem coprime_last (hp : p.Monic) (hd : p.natDegree = n+1)
    (hq : q.Monic) (he : q.natDegree = m+1) (pq : IsCoprime p q)
    {v : V} (hv : v ∈ first A J U p n) : Last A J (first A J U p n) q m (J v) := by
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨y,hy,ey⟩ := inverse_first hp hd pq hx
  refine ⟨fun i => (shift p n ^ i.val) y 0, mem_box.mpr
    (fun i => part_first (powers hy i.val) 0), ?_, (last_entry hq he hy).trans (congrArg J ey)⟩
  intro i hi
  rw [pencil_entry, shift_early _ _ _ hi]
  dsimp only
  rw [row (powers hy i.val) 0,pow_succ',Module.End.mul_apply,sub_self]

end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.annihilate_zero
#print axioms Graviterra.Primary.Chain.closed
#print axioms Graviterra.Primary.Chain.coprime_last
