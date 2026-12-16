import TetraStereo.Combinatorics.UniversalExchangeBandsMotion
import Mathlib.Data.Nat.PrimeFin

/-! # Arbitrary compatibility families from powers of a single rotation -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
open UniversalStereo Set

open Nat

variable {n d : ℕ} [NeZero n] {ds : List ℕ} {P S : Finset ℕ}

/-- The test is an actual operation fixed before the shape is chosen. -/
def probe (n p : ℕ) := step n ^ ordCompl[p] n

theorem congruence (h : d ∈ ds) (hd : d ∣ n) {p : ℕ} (hp : p.Prime) :
    Moves (marking n) (space n ds) (pose d 1) (probe n p) ↔ ¬ p ∣ d := by
  rw [probe,period h hd]
  exact ⟨fun a z => not_dvd_ordCompl hp (NeZero.ne n) (z.trans a),
    dvd_ordCompl_of_dvd_not_dvd hd⟩

def jointly (n : ℕ) (D : Set (XYZ (Site n) → ℝ)) (S : Finset ℕ) :=
  ∃ x ∈ D, ∀ p ∈ S, Moves (marking n) D x (probe n p)

theorem jointly_iff (divs : ∀ d ∈ ds, d ∣ n) (pr : ∀ p ∈ S, p.Prime) :
    jointly n (space n ds) S ↔ ∃ d ∈ ds, ∀ p ∈ S, ¬ p ∣ d := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨_,d,b,a,f⟩ := (mem_iff _).mp hx
    refine ⟨d,b,fun p hp e => ?_⟩
    exact not_dvd_ordCompl (pr _ hp) (NeZero.ne n)
      (e.trans (necessary (divs _ b) f (h _ hp)))
  rintro ⟨d,b,c⟩
  exact ⟨_,pose_mem b 1,fun p hp => (congruence b (divs _ b) (pr _ hp)).mpr (c p hp)⟩

def product (P : Finset ℕ) := ∏ p ∈ P, p

theorem product_iff (pr : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ product P ↔ p ∈ P := by
  unfold product
  induction P using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q P nq ih =>
    rw [Finset.prod_insert nq,hp.dvd_mul,
      prime_dvd_prime_iff_eq hp (pr q (Finset.mem_insert_self _ _)),
      ih (fun r h => pr r (Finset.mem_insert_of_mem h)),Finset.mem_insert]

theorem product_pos (pr : ∀ p ∈ P, p.Prime) : 0 < product P :=
  Finset.prod_pos (fun p h => (pr p h).pos)

def codes (P : Finset ℕ) (facets : List (Finset ℕ)) :=
  facets.map fun F => product (P \ F)

omit [NeZero n] in
theorem code_divides (h : product P ∣ n) (F : Finset ℕ) : product (P \ F) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans h

/-- One ring and one shift realize the downward closure of any prescribed
list of faces. The list enters through the allowed distance words. -/
theorem universality (pr : ∀ p ∈ P, p.Prime) (h : product P ∣ n)
    (facets : List (Finset ℕ)) (sub : S ⊆ P) :
    jointly n (space n (codes P facets)) S ↔ ∃ F ∈ facets, S ⊆ F := by
  have divs : ∀ d ∈ codes P facets, d ∣ n := by
    intro d hd
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hd
    exact code_divides h F
  rw [jointly_iff divs (fun _ b => pr _ (sub b))]
  constructor
  · rintro ⟨d,hd,a⟩
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hd
    have r : ∀ p ∈ P \ F, p.Prime := fun p b => pr p (Finset.mem_sdiff.mp b).1
    refine ⟨F,hF,?_⟩
    intro p b
    by_contra e
    exact a p b ((product_iff r (pr p (sub b))).mpr (Finset.mem_sdiff.mpr ⟨sub b,e⟩))
  rintro ⟨F,hF,a⟩
  have r : ∀ p ∈ P \ F, p.Prime := fun p b => pr p (Finset.mem_sdiff.mp b).1
  refine ⟨_,List.mem_map.mpr ⟨F,hF,rfl⟩,?_⟩
  intro p b u
  exact (Finset.mem_sdiff.mp ((product_iff r (pr p (sub b))).mp u)).2 (a b)

assert_kernel_only congruence
assert_kernel_only jointly_iff
assert_kernel_only product_iff
assert_kernel_only product_pos
assert_kernel_only code_divides
assert_kernel_only universality
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
