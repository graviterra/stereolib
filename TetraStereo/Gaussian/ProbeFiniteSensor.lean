import TetraStereo.Gaussian.ProbeGraphs
import TetraStereo.Gaussian.ProbeSlot
import TetraStereo.Gaussian.ProbeSplit

/-!
# Graviterra — exact reduction of the graph distance to one shear kernel

The fixed finite probe is the same exterior-slot graph used on the
limiting function space. For integer exponents a and b the distance
is one minus the defect of the shift with parameter 4(b-a).
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage
open Shear Function

section
variable {V : Type} [AddCommGroup V] {A B H : AddMonoid.End V}

lemma diag_injective (e : diag A A = diag B B) : A = B :=
  AddMonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun e (x,0))

lemma diag_bijective (e : Bijective (diag A A)) : Bijective A := by
  constructor
  · intro x y h
    have q : diag A A (x,0) = diag A A (y,0) := Prod.ext h rfl
    exact congrArg Prod.fst (e.1 q)
  intro y
  obtain ⟨x,hx⟩ := e.2 (y,0)
  exact ⟨x.1,congrArg Prod.fst hx⟩

theorem graph_action (I : Type) (h : H * A = B * H) (e : Bijective H) :
    (graph I A).map (repeatFrame I (diag H H)) = graph I B := by
  have u (x : V) : H (A x) = B (H x) := DFunLike.congr_fun h x
  have d : Bijective (diag H H) := by
    refine ⟨diag_inj e.1 e.1,fun x => ?_⟩
    obtain ⟨y,hy⟩ := e.2 x.1
    obtain ⟨z,hz⟩ := e.2 x.2
    exact ⟨(y,z),Prod.ext hy hz⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    change H (x i).2 = B (H (x i).1)
    rw [hx i,u]
  intro hy
  obtain ⟨x,rfl⟩ := (repeatFrame_bij I (diag H H) d).2 y
  refine ⟨x,fun i => e.1 ?_,rfl⟩
  rw [u]
  exact hy i

end

variable (N m : ℕ)

def motion (c : ℤ) := affineHalf (T N 1 c m) 1 c

def slopeAt (a : ℤ) := affineHalf (T N 3 (-4*a) m) 3 (-4*a)

def trial (I : Type) : AddSubgroup (I → Stage N (m+1)) := graph I (slopeAt N m 0)

theorem motion_bij (c : ℤ) : Bijective (motion N m c) := by
  apply diag_bijective
  change Bijective (T N 1 c (m+1))
  have h (b : ℤ) : LeftInverse (T N 1 (-b) (m+1)) (T N 1 b (m+1)) := by
    intro x
    change (T N 1 (-b) (m+1) * T N 1 b (m+1)) x = x
    rw [T_mul,one_mul,one_mul,neg_add_cancel,T_one]
    rfl
  refine ⟨(h c).injective,?_⟩
  have e := (h (-c)).surjective
  rwa [neg_neg] at e

theorem ratio (a b : ℤ) :
    slopeAt N m a = motion N m (4*(b-a)) * slopeAt N m b := by
  apply diag_injective
  rw [← diag_mul]
  change T N 3 (-4*a) (m+1) = T N 1 (4*(b-a)) (m+1) * T N 3 (-4*b) (m+1)
  rw [T_mul,one_mul,one_mul]
  congr 1
  ring

theorem slope_bij (a : ℤ) : Bijective (slopeAt N m a) := by
  rw [ratio N m a 0]
  have h : Bijective (slopeAt N m 0) := by
    apply diag_bijective
    unfold slopeAt
    rw [mul_zero]
    exact L_bij N (m+1)
  exact (motion_bij N m _).comp h

theorem move (a : ℤ) :
    motion N m (a*2) * slopeAt N m 0 = slopeAt N m a * motion N m (a*2) := by
  apply diag_injective
  rw [← diag_mul,← diag_mul]
  change T N 1 (a*2) (m+1) * T N 3 (-4*0) (m+1) =
    T N 3 (-4*a) (m+1) * T N 1 (a*2) (m+1)
  rw [T_mul,T_mul,one_mul,mul_one]
  congr 1
  ring

variable (I : Type)

theorem trial_graph (a : ℤ) :
    (trial N m I).map (translate I N (m+1) a) = graph I (slopeAt N m a) :=
  graph_action I (move N m a) (motion_bij N m _)

theorem trial_window :
    (trial N m I : Set (I → Stage N (m+1))) =
      window (repeatFrame I (left N (m+1))) (repeatFrame I (L N (m+1)) *
        repeatFrame I (swap N (m+1)) * repeatFrame I (left N (m+1))) := by
  let D := affineHalf (T N 3 0 m) 3 0
  have h : slopeAt N m 0 = D := by unfold slopeAt; rw [mul_zero]
  ext x
  change (∀ i, (x i).2 = slopeAt N m 0 (x i).1) ↔
    x - repeatFrame I (left N (m+1)) x =
      (repeatFrame I (L N (m+1)) * repeatFrame I (swap N (m+1)) *
        repeatFrame I (left N (m+1))) x
  rw [h]
  constructor
  · intro hx
    funext i
    change ((x i).1 - (x i).1,(x i).2 - 0) = (D 0,D (x i).1)
    rw [sub_self,sub_zero,map_zero,hx i]
  intro hx i
  have e : (x i).2 - 0 = D (x i).1 := congrArg Prod.snd (congrFun hx i)
  rwa [sub_zero] at e

variable [Finite I] [Nonempty I]

theorem exact_gap (hN : 0 < N) (a b : ℤ) :
    gap ((trial N m I).map (translate I N (m+1) a))
        ((trial N m I).map (translate I N (m+1) b)) =
      1 - defect (T N 1 (4*(b-a)) (m+1) - 1) := by
  letI : Nontrivial (Stage N m) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [card_stage]
    exact one_lt_pow₀ (by decide) (by positivity)
  rw [trial_graph,trial_graph]
  exact graph_gap I _ _ (ratio N m a b) (slope_bij N m b)

#print axioms graph_action
#print axioms move
#print axioms ratio
#print axioms trial_graph
#print axioms trial_window
#print axioms exact_gap

end Graviterra.Probe.FiniteStage
