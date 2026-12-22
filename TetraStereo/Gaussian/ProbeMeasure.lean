import TetraStereo.Gaussian.ProbeSplit
import TetraStereo.Gaussian.HatRankMetric

/-!
# Graviterra — the normalized rank distance on unary arithmetic labels

This is the arithmetic rank metric via the canonical identification
of a vector with a tuple on a one-point index set. A pair of literal
complements has distance one and ranks summing to one.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Set

variable {S : System} {X Y Z : Set (Space S)}

def unary (X : Set (Space S)) : Set (Unit → Space S) := {x | x () ∈ X}

def dist (X Y : Set (Space S)) : ℝ := weight X + weight Y - 2 * weight (X ∩ Y)

lemma single : Hat.Single X ↔ Named (unary X) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,rfl⟩
  rintro ⟨P,e⟩
  exact ⟨P,Set.ext fun x => Set.ext_iff.mp e (fun _ => x)⟩

lemma single_cap (hx : Hat.Single X) (hy : Hat.Single Y) : Hat.Single (X ∩ Y) := by
  obtain ⟨A,rfl⟩ := hx
  obtain ⟨B,rfl⟩ := hy
  exact ⟨_,un_inf A B⟩

lemma trivial (S : System) : Hat.Single ({0} : Set (Space S)) :=
  ⟨⊥,(un_zero_iff _).mpr (dim_bot _ _)⟩

lemma weight_zero (S : System) : weight ({0} : Set (Space S)) = 0 := by
  rw [← (un_zero_iff (⊥ : Label S Unit)).mpr (dim_bot _ _),weight_un,dim_bot]

lemma weight_whole (S : System) : weight (Set.univ : Set (Space S)) = 1 := by
  have he : un (⊤ : Label S Unit) = univ := by rw [un,hat_top]; rfl
  rw [← he,weight_un,dim_top,Fintype.card_unit,Nat.cast_one]

lemma dist_gap : dist X Y = gap (unary X) (unary Y) := rfl

lemma dist_eq_zero : dist X X = 0 := by
  rw [dist,inter_self]
  ring

lemma dist_trivial (hx : Hat.Single X) : dist X {0} = weight X := by
  obtain ⟨P,rfl⟩ := hx
  have h : ({0} : Set (Space S)) ⊆ un P := singleton_subset_iff.mpr (hat_zero P)
  rw [dist,inter_eq_self_of_subset_right h,weight_zero]
  ring

lemma symmetry (X Y : Set (Space S)) : dist X Y = dist Y X := by
  rw [dist,dist,inter_comm,add_comm]

lemma triangle (hx : Hat.Single X) (hy : Hat.Single Y) (hz : Hat.Single Z) :
    dist X Z ≤ dist X Y + dist Y Z :=
  gap_triangle (single.mp hx) (single.mp hy) (single.mp hz)

lemma add_ranks (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    weight X + weight Y = 1 := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  have hi : dim (P ⊓ Q) = 0 := (un_zero_iff _).mp ((un_inf P Q).trans h.1)
  have he : hat (P ⊔ Q) = hat (⊤ : Label S Unit) := by
    rw [hat_sup,hat_top]
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨x,hx,y,hy,e⟩ := h.2 (z ())
    exact ⟨fun _ => x,hx,fun _ => y,hy,funext fun j => by cases j; exact e⟩
  rw [weight_un,weight_un,← dim_modular,hi,dim_eq_hat he,dim_top,Fintype.card_unit,
    Nat.cast_one,add_zero]

theorem maximal (hx : Hat.Single X) (hy : Hat.Single Y) (h : Complements X Y) :
    dist X Y = 1 := by
  rw [dist,add_ranks hx hy h,h.1,weight_zero,mul_zero,sub_zero]

#print axioms dist_gap
#print axioms triangle
#print axioms add_ranks
#print axioms maximal

end Graviterra.Probe
