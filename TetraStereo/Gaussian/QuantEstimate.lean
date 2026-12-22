import TetraStereo.Gaussian.QuantWire
import TetraStereo.Gaussian.ScalarDegree

/-!
# Graviterra — Cauchy lower bounds in the ranked binary diagram

Specialization data concern distinct points and ranks of observable tests.
The disjointness estimate and the vanishing of the generic agreement are
proved here. Neither is a hypothesis on the approximating relation.
-/

noncomputable section
namespace Graviterra.Quant
open ScalarCauchy ScalarOrbit ScalarDegree Function

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {d h : ℕ}

/-- Unary and binary rank laws on the distinguished subspaces only. -/
structure Geometry (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  U : Rank K W
  good : Submodule K (W × W) → Prop
  dim : Submodule K (W × W) → ℝ
  sup : ∀ {S T}, good S → good T → good (S ⊔ T)
  add : ∀ {S T}, good S → good T → Disjoint S T → dim (S ⊔ T) = dim S + dim T
  mono : ∀ {S T}, good S → good T → S ≤ T → dim S ≤ dim T
  square : ∀ {E}, U.good E → good (E.prod E) ∧ dim (E.prod E) = 2 * U.dim E
  line : ∀ (a : K) {E}, U.good E → good (ray a E) ∧ dim (ray a E) = U.dim E
  test : ∀ (a : K) {R}, good R → U.good (slice a R)
  nullity : ∀ (a : K) (T : Module.End K W), good T.graph →
    U.dim (LinearMap.range (T - a • LinearMap.id)) +
    U.dim (LinearMap.ker (T - a • LinearMap.id)) = 1

variable (D : Geometry K W)

def distance (a : K) (R : Submodule K (W × W)) : ℝ :=
  1 + D.dim R - 2 * D.U.dim (slice a R)

def error (a : K) (T : Module.End K W) : ℝ :=
  D.U.dim (LinearMap.range (T - a • LinearMap.id))

theorem slice_ker (a : K) (T : Module.End K W) :
    slice a T.graph = LinearMap.ker (T - a • LinearMap.id) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact eq_comm

theorem error_eq (a : K) (T : Module.End K W) (g : D.good T.graph) :
    error D a T = 1 - D.U.dim (slice a T.graph) := by
  rw [slice_ker, eq_sub_iff_add_eq]
  exact D.nullity a T g

theorem ray_slice_le (a : K) (R : Submodule K (W × W)) : ray a (slice a R) ≤ R := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change y = a • x at hy
  rw [hy]
  exact hx

theorem slice_le (a : K) {R : Submodule K (W × W)} (g : D.good R) :
    D.U.dim (slice a R) ≤ D.dim R ∧ D.U.dim (slice a R) ≤ 1 := by
  have gs := D.test a g
  obtain ⟨gl,hl⟩ := D.line a gs
  refine ⟨hl.ge.trans (D.mono gl g (ray_slice_le _ _)),?_⟩
  by_cases he : slice a R = ⊤
  · rw [he,D.U.one]
  · exact (D.U.lt gs D.U.top (lt_top_iff_ne_top.mpr he)).le.trans_eq D.U.one

/-- Different slopes give disjoint binary subspaces, even for multivalued R. -/
theorem two_slopes {a b : K} (ab : a ≠ b) {R : Submodule K (W × W)} (g : D.good R) :
    D.U.dim (slice a R) + D.U.dim (slice b R) ≤ D.dim R := by
  have hd : Disjoint (ray a (slice a R)) (ray b (slice b R)) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro ⟨x,y⟩ ⟨_,ha⟩ ⟨_,hb⟩
    change y = a • x at ha
    change y = b • x at hb
    have hs : (a-b) • x = 0 := by rw [sub_smul, ← ha, ← hb, sub_self]
    have hz := (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr ab)
    exact Prod.ext hz (by change y = 0; rw [ha,hz,smul_zero])
  obtain ⟨ga,ea⟩ := D.line a (D.test a g)
  obtain ⟨gb,eb⟩ := D.line b (D.test b g)
  rw [← ea, ← eb, ← D.add ga gb hd]
  exact D.mono (D.sup ga gb) g (sup_le (ray_slice_le _ _) (ray_slice_le _ _))

/-- x is the named scalar and a the target value. The branch points t are
compared at the common slope u. At each independent s, an alternative slope
has the original agreement rank. Translates of u are tested only at x. -/
structure Trials (L : Label K W h) (d : ℕ) (x a : K) where
  u : K
  t : Fin d → K
  s : Fin d → K
  ht : Injective t
  hs : Injective s
  apart : ∀ i j, s i ≠ t j
  ranks : Ranks L u s t
  budget : Budget L u s t ranks h
  compat : ∀ r, ranks.unary (agreement L u r) = D.U.dim (slice u (response L r))
  good : D.good (response L x)
  near : ∀ j, D.U.dim (slice u (response L (t j))) = D.U.dim (slice a (response L x))
  at_s : ∀ i, D.good (response L (s i)) ∧ D.dim (response L (s i)) = D.dim (response L x)
  other : ∀ i, ∃ v, u ≠ v ∧
    D.U.dim (slice v (response L (s i))) = D.U.dim (slice a (response L x))
  b : ℝ
  far : ∀ i, D.U.dim (slice u (response L (s i))) = b
  c : ℕ → K
  hc : Injective c
  start : c 0 = u
  translates : ∀ j, D.U.dim (slice (c j) (response L x)) = b

variable {D} {x a : K} {L : Label K W h} (P : Trials D L d x a)
include P

/-- Totality at the named scalar alone suffices. No graph-transfer
assumption is required at any auxiliary Cauchy point. -/
theorem Trials.generic (T : Module.End K W) (htotal : response L x = T.graph) :
    P.b = 0 := by
  have eq (j : ℕ) : agree T (fun k => P.c k • LinearMap.id) j =
      slice (P.c j) (response L x) := by rw [htotal,slice_ker]; rfl
  rw [← P.translates 0, P.start, ← P.compat x, ← P.ranks.zero]
  apply congrArg P.ranks.unary
  apply generic_zero L P.u x T P.c P.hc P.start D.U
  · intro j
    rw [eq]
    exact D.test _ P.good
  · intro j
    rw [eq,eq,P.translates,P.translates]
  · intro v
    change (v,P.u • v) ∈ response L x ↔ _
    rw [htotal]
    exact eq_comm

theorem Trials.total_lower (hd : 0 < d) (T : Module.End K W)
    (htotal : response L x = T.graph) :
    1 - min 1 ((h : ℝ) / d) ≤ error D a T := by
  have lb := wire_bound L P.u P.s P.t P.ranks P.hs P.ht P.apart P.budget
    (fun i => (P.compat _).trans (P.near i)) (fun i => (P.compat _).trans (P.far i))
  rw [Fintype.card_fin,P.generic T htotal,sub_zero,mul_comm] at lb
  rw [error_eq D a T (htotal ▸ P.good), ← htotal]
  exact sub_le_sub_left (le_min (slice_le D a P.good).2
    ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr lb)) _

theorem Trials.lower (hd : 0 < d) :
    1 - min (min (D.dim (response L x)) (2 - D.dim (response L x))) ((h : ℝ) / d)
      ≤ distance D a (response L x) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨v,hv,ev⟩ := P.other i
  have dis := two_slopes D hv (P.at_s i).1
  rw [ev,P.far,(P.at_s i).2] at dis
  have lb := relation_bound L P.u P.s P.t P.ranks P.hs P.ht P.apart P.budget
    (fun j => (P.compat _).trans (P.near j)) (fun j => (P.compat _).trans (P.far j)) dis
  rw [Fintype.card_fin] at lb
  obtain ⟨hle,hone⟩ := slice_le D a P.good
  unfold distance
  rw [sub_le_comm]
  exact le_min (le_min (by linarith only [hle]) (by linarith only [hone])) (by linarith only [lb])

#print axioms slice_ker
#print axioms error_eq
#print axioms two_slopes
#print axioms Trials.generic
#print axioms Trials.total_lower
#print axioms Trials.lower

end Graviterra.Quant
end
