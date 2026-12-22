import TetraStereo.Gaussian.ScalarColumnPrediction

/-!
# Graviterra — interpolation between consecutive lengths

A fraction t of the last entry costs t times the rank of the last
fibre. The first m entries are charged in full. This interpolates
a test on trajectories of a fixed operator.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]
  {P : Set (Index (n+1) J → Space S)}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def blend (t a b : ℝ) := (1-t)*a + t*b

theorem blend_le {t a b u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ u) (hb : b ≤ v) :
    blend t a b ≤ blend t u v := add_le_add
  (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)

def charge (t : ℝ) (P : Set (Index (n+1) J → Space S)) :=
  blend t (rank (select prev '' P)) (rank P)

def profit (X : Space S →+ Space S) (t : ℝ) (P : Set (Index (n+1) J → Space S)) :=
  ((n:ℝ)+1+t) * rank (list X P) - charge t P

def valueAt (X : Space S →+ Space S) (q : ℝ) (R : Set (J ⊕ J → Space S))
    (Z : Set (J → Space S)) :=
  q * (rank (agreement R X) - rank Z) - (rank (start R) - rank Z)

def Affordable (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    D.has R → D.has Z → VerticalIn R Z → valueAt X q R Z ≤ 0

def Fractional (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) (t : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {P : Set (Index (n+1) J → Space S)}, D.has P → profit X t P ≤ 0

theorem charge_eq (t : ℝ) (hp : (ambient S).alg.has P) :
    charge t P = rank (select prev '' P) + t * rank (fibre P) := by
  have e : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [charge,blend,e]
  ring

omit [Fintype J] in
theorem profit_eq (t : ℝ) :
    profit X t P = blend t (((n:ℝ)+1) * rank (list X P) - rank (select prev '' P)) (gain X P) := by
  rw [profit,charge,gain,Nat.cast_succ,blend,blend]
  ring

theorem charge_paths (hr : (ambient S).alg.has R)
    (hz : (ambient S).alg.has Z) (det : VerticalIn R Z)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    charge t (paths R (n+1)) ≤ rank (start R) + ((n:ℝ)+t)*rank Z := by
  have sel := select_has (ambient S).alg (prev (J := J) (n := n+1))
  have b : rank (select prev '' paths R (n+1)) ≤ rank (paths R n) :=
    mono (ranks S) (image_has sel (old hr (n+1))) (old hr n)
      (image_subset_iff.mpr fun _ h => h.1)
  apply le_trans (blend_le ht (b.trans (cost hr hz det n)) (cost hr hz det (n+1)))
  rw [blend,Nat.cast_succ]
  exact le_of_eq (by ring)

theorem predict_paths (hd : InAmbient (ambient S) D) (hr : D.has R) (hz : D.has Z)
    (det : VerticalIn R Z) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    valueAt X ((n:ℝ)+1+t) R Z ≤ profit X t (paths R (n+1)) := by
  have e := mul_le_mul_of_nonneg_left (agreement_le hd hr hx keep (n+1))
    (add_nonneg (by positivity : 0 ≤ (n:ℝ)+1) ht.1)
  rw [valueAt,profit]
  linarith only [e,charge_paths (hd hr) (hd hz) det ht n]

theorem fraction_charge {Y : Set (Fin (n+1) × J → Space S)}
    (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Y) (t : ℝ) :
    charge t P - charge t (restrictInput P prev Y) = rank P - rank (restrictInput P prev Y) := by
  have hw := restrict_has prev hp hz
  have e : fibre (restrictInput P prev Y) = fibre P := by
    ext v
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [mem_preimage,h.2]; exact (ambient S).zero hz⟩,h.2⟩⟩
  have a : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  have b : rank (restrictInput P prev Y) = rank (select prev '' restrictInput P prev Y) +
      rank (fibre (restrictInput P prev Y)) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hw
  rw [charge_eq t hp,charge_eq t hw,a,b,e]
  ring

theorem profit_upper (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    profit X t P ≤ blend t (gain X (select prev '' P)) (gain X P) := by
  rw [profit_eq]
  exact blend_le ht (sub_le_sub (mul_le_mul_of_nonneg_left (prefix_rank hx hp)
    (by positivity : 0 ≤ (n:ℝ)+1)) le_rfl) le_rfl

#print axioms charge_eq
#print axioms profit_eq
#print axioms predict_paths
#print axioms fraction_charge
#print axioms profit_upper

end Graviterra.ScalarIteration
end
