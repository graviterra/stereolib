import TetraStereo.Gaussian.PrimaryCharge
import TetraStereo.Gaussian.PrimaryWeighted

/-!
# Graviterra — the residual generic rank from independent powers

On a piece of relative mass γ a restricted old label has rank γ times
its local old rank. The actual pencil kernel gives, for every n, a list
of n+1 powers satisfying the first n rows of the old shift pencil. Its
full list rank is bounded by the invariant-space compression theorem,
including mixtures. The missing last row costs a bounded error. This
determines the residual rank without assuming any generic evaluation
formula, including for γ = 0 or γ = 1.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Companion

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W} {Z G : Submodule K V}

def chainSpace (A J : V →ₗ[K] W) (Z : Submodule K V) (n : ℕ) :=
  box Z n ⊓ ker ((removeLast K W n).comp (pencil A J 0 n))

def tested (A J : V →ₗ[K] W) (T : Module.End K V) := A - J.comp T

def roots (A J : V →ₗ[K] W) (T : Module.End K V) (U : Submodule K V) :=
  U ⊓ ker (tested A J T)

theorem orbit_chain {T : Module.End K V} (n : ℕ)
    (inv : ∀ x ∈ roots A J T (Z ⊓ G), T x ∈ roots A J T (Z ⊓ G)) :
    roots A J T (Z ⊓ G) ≤ (chainSpace A J Z n).comap (orbit T n) ⊓ G := by
  intro x hx
  have power (k : ℕ) : (T^k) x ∈ roots A J T (Z ⊓ G) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',Module.End.mul_apply]; exact inv _ ih
  refine ⟨⟨mem_box.mpr (fun i => (power i.val).1.1), mem_ker.mpr ?_⟩,hx.1.2⟩
  funext i
  change pencil A J 0 n (orbit T n x) i.castSucc = 0
  rw [pencil_entry, shift_early _ _ _ i.isLt]
  simp only [orbit,pi_apply,Fin.val_castSucc,pow_succ',Module.End.mul_apply]
  exact mem_ker.mp (power i.val).2

/-- Evidence for applying the independent coefficient bound at one old
list predicate. Different list lengths may use different lattices. -/
structure ListTest (K : Type*) [Field K] (n : ℕ) (m c : ℝ) where
  F : Type*
  [field : Field F]
  [algebra : Algebra K F]
  a : Fin (n+1) → F
  indep : LinearIndependent K a
  arity : ℕ
  L : Type*
  [lattice : CompleteLattice L]
  group : Type*
  action : group → L ≃o L
  M : L → ℝ
  C : L → ℝ
  r : L → ℝ
  strict : StrictMono r
  mix : Minimum.Mixed a K (Fin arity) action M C
  list : L
  old : M list = m
  new : C list = c

attribute [local instance] ListTest.field ListTest.algebra ListTest.lattice

theorem ListTest.bound {n : ℕ} {m c : ℝ} (D : ListTest K n m c) :
    ((n:ℝ)+1) * c ≤ m := by
  have h := D.mix.bound D.indep D.r D.strict D.list
  rw [D.old,D.new,Fintype.card_fin,Nat.cast_succ] at h
  exact h

/-- A positive-mass event suffices if its two average ranks approximate
the specified ranks from the required sides. This avoids requiring that
rank on a nonatomic base preserve all nested limits simultaneously at
a fixed point. -/
structure ListApprox (K : Type*) [Field K] (n : ℕ) (m c ε : ℝ) where
  M : ℝ
  C : ℝ
  w : ℝ
  pos : 0 < w
  upper : M ≤ (m+ε)*w
  lower : (c-ε)*w ≤ C
  test : ListTest K n M C

def LocalList (K : Type*) [Field K] (n : ℕ) (m c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ListApprox K n m c ε

def ListTest.localize {n : ℕ} {m c : ℝ} (D : ListTest K n m c) : LocalList K n m c :=
  fun ε h => ⟨m,c,1,one_pos,by simpa using h.le,by simpa using h.le,D⟩

theorem LocalList.bound {n : ℕ} {m c : ℝ} (D : LocalList K n m c) :
    ((n:ℝ)+1)*c ≤ m := by
  apply le_of_forall_pos_le_add
  intro ε h
  let δ := ε / ((n:ℝ)+2)
  have pos : 0 < (n:ℝ)+2 := by positivity
  let A := D δ (div_pos h pos)
  have e := (mul_le_mul_of_nonneg_left A.lower (show (0:ℝ) ≤ n+1 by positivity)).trans
    (A.test.bound.trans A.upper)
  rw [← mul_assoc] at e
  have b : δ * ((n:ℝ)+2) = ε := div_mul_cancel₀ _ pos.ne'
  linarith only [b,le_of_mul_le_mul_right e A.pos]

structure Residual (R : Ranks A J) (Z G : Submodule K V) (T : Module.End K V)
    (γ : ℝ) where
  ok : R.good Z
  nonneg : 0 ≤ γ
  restrict_r : ∀ {S}, R.good S → R.r (S ⊓ G) = γ * R.r S
  restrict_u : ∀ {S}, R.good S → R.u ((S ⊓ G).map J) = γ * R.u (S.map J)
  stable : ∀ {S}, R.good S → Invariant A J S → Invariant A J (S ⊓ G)
  preserves : ∀ {S}, R.good S → ∀ x ∈ S ⊓ G, T x ∈ S ⊓ G
  commutes : ∃ D : Module.End K W, ∀ x, A (T x) = D (A x) ∧ J (T x) = D (J x)
  actual_nullity : ∀ {S}, R.good S → R.r (S ⊓ G) =
    R.r (roots A J T (S ⊓ G)) + R.u ((S ⊓ G).map (tested A J T))
  prefix_nullity : ∀ n : ℕ, ((n:ℝ)+1)*R.r Z = R.inputs n (chainSpace A J Z n) +
    R.outputs n ((image A J Z 0 n).map (removeLast K W n))
  restrict_lists : ∀ n, R.inputs n (chainSpace A J Z n ⊓ box G n) =
    γ * R.inputs n (chainSpace A J Z n)
  lists : γ ≠ 0 → ∀ n, LocalList K n (R.inputs n (chainSpace A J Z n ⊓ box G n))
    (R.r ((chainSpace A J Z n).comap (orbit T n) ⊓ G))

namespace Residual
variable {R : Ranks A J} {T : Module.End K V} {γ : ℝ} (D : Residual R Z G T γ)
include D

theorem closed_roots (x : V) (hx : x ∈ roots A J T (Z ⊓ G)) :
    T x ∈ roots A J T (Z ⊓ G) := by
  obtain ⟨d,hd⟩ := D.commutes
  refine ⟨D.preserves D.ok x hx.1,mem_ker.mpr ?_⟩
  have e : A x = J (T x) := sub_eq_zero.mp (mem_ker.mp hx.2)
  rw [tested,sub_apply,comp_apply,(hd x).1,(hd (T x)).2,e,sub_self]

theorem image_small {S : Submodule K V} (ok : R.good S) (h : Invariant A J S) :
    (S ⊓ G).map (tested A J T) ≤ (S ⊓ G).map J := by
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.sub_mem _ (D.stable ok h (Submodule.mem_map_of_mem hx))
    (Submodule.mem_map_of_mem (D.preserves ok x hx))

theorem lower : γ * R.generic Z ≤ R.r (roots A J T (Z ⊓ G)) := by
  rcases D.nonneg.eq_or_lt with e|p
  · rw [← e,zero_mul]
    have s := D.restrict_r R.bot
    rw [bot_inf_eq,← e,zero_mul] at s
    exact s.symm.trans_le (R.mono_r bot_le)
  rw [mul_comm,← le_div_iff₀ p]
  apply csSup_le (R.nonempty Z)
  rintro _ ⟨S,le,ok,h,rfl⟩
  rw [le_div_iff₀ p]
  have inside : roots A J T (S ⊓ G) ≤ roots A J T (Z ⊓ G) :=
    inf_le_inf_right _ (inf_le_inf_right _ le)
  have a := D.actual_nullity ok
  have b := R.mono_u (D.image_small ok h)
  rw [D.restrict_r ok] at a
  rw [D.restrict_u ok] at b
  linarith only [a,b,R.mono_r inside]

theorem prefix_bound (n : ℕ) :
    R.inputs n (chainSpace A J Z n) ≤ ((n:ℝ)+1)*R.generic Z + 2*R.u ⊤ := by
  have a := R.charge D.ok R.bot bot_le (by simp [Invariant])
    (supplies_bot (p := (0:K[X])) (n := n))
  rw [Submodule.map_bot,R.zero,zero_add,bot_sup_eq, Ranks.excess] at a
  have b := R.nullity D.ok 0 n
  rw [R.split D.ok] at b
  have u := R.mono_u (show (first A J Z 0 n).map J ≤ ⊤ from le_top)
  have v := R.mono_u (show lastSpace (image A J Z 0 n) ≤ ⊤ from le_top)
  linarith only [a,b,u,v,D.prefix_nullity n]

theorem powers_bound (n : ℕ) :
    ((n:ℝ)+1)*R.r (roots A J T (Z ⊓ G)) ≤
      γ * (((n:ℝ)+1)*R.generic Z + 2*R.u ⊤) := by
  have h := mul_le_mul_of_nonneg_left (R.mono_r (orbit_chain n D.closed_roots))
    (show 0 ≤ (n:ℝ)+1 by positivity)
  by_cases zero : γ = 0
  · have low := R.mono_r (show roots A J T (Z ⊓ G) ≤ Z ⊓ G from inf_le_left)
    rw [D.restrict_r D.ok,zero,zero_mul] at low
    rw [zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) low
  have b := (D.lists zero n).bound
  rw [D.restrict_lists] at b
  exact h.trans (b.trans (mul_le_mul_of_nonneg_left (D.prefix_bound n) D.nonneg))

theorem kernel_rank : R.r (roots A J T (Z ⊓ G)) = γ * R.generic Z := by
  apply le_antisymm _ D.lower
  by_contra! h
  have p := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (γ * (2*R.u ⊤) / (R.r (roots A J T (Z ⊓ G)) - γ*R.generic Z))
  have e := (div_lt_iff₀ p).mp hn
  linarith only [D.powers_bound n,p,e]

theorem image_rank :
    R.u ((Z ⊓ G).map (tested A J T)) = γ * (R.r Z - R.generic Z) := by
  have e := D.actual_nullity D.ok
  rw [D.restrict_r D.ok,D.kernel_rank] at e
  linarith

end Residual
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.orbit_chain
#print axioms Graviterra.Primary.Chain.ListTest.bound
#print axioms Graviterra.Primary.Chain.ListTest.localize
#print axioms Graviterra.Primary.Chain.LocalList.bound
#print axioms Graviterra.Primary.Chain.Residual.powers_bound
#print axioms Graviterra.Primary.Chain.Residual.kernel_rank
#print axioms Graviterra.Primary.Chain.Residual.image_rank
