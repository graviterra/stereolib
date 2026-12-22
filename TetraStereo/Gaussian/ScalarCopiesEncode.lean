import TetraStereo.Gaussian.ScalarCopiesBroadcast
import TetraStereo.Gaussian.ScalarCopiesChart

/-!
# Graviterra — refining the common Gaussian components

A surjection of finite index sets allocates a nonempty group of
coordinates to each original component. Its encoding is bijective
onto the same set of arrays for every such allocation.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable

variable {I E : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

structure Allocation (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
    (p : E → I) where
  charts : ∀ i, Chart (model I u hu) {e // p e = i}

namespace Allocation
local notation "B" => broadcast u hu
local notation "W" => V I u hu

variable {p : E → I} (a : Allocation u hu p)

theorem exists_of_surjective [Module ℚ W] [Fintype E] (h : Surjective p) :
    Nonempty (Allocation u hu p) := by
  classical
  exact ⟨⟨fun i => Classical.choice (FiniteCopies.charts _ _ (Set.nonempty_coe_sort.mpr (h i)))⟩⟩

def encode (x : W) (e : E) : W := (a.charts (p e)).out (B (p e) x) ⟨e,rfl⟩

theorem fibre (x : W) (i : I) (e : {e // p e = i}) :
    a.encode x e = (a.charts i).out (B i x) e := by
  rcases e with ⟨e,rfl⟩
  rfl

theorem inj [DecidableEq I] : Injective a.encode := by
  intro x y h
  apply ext_broadcast u hu
  intro i
  apply (a.charts i).bij.1
  funext e
  rw [← a.fibre,← a.fibre,h]

theorem fixed (x : W) (e : E) (i : I) : B i (a.encode x e) = a.encode x e := by
  unfold encode
  rw [← (a.charts _).natural _ (broadcast_graph u hu i),broadcast_twice]

theorem onto_fixed [DecidableEq I] (z : E → W)
    (h : ∀ e i, B i (z e) = z e) : ∃ x, a.encode x = z := by
  choose f hf using fun i => (a.charts i).bij.2 (fun e => z e)
  have hfix (i) : B i (f i) = f i := by
    apply (a.charts i).bij.1
    funext e
    rw [(a.charts i).natural _ (broadcast_graph u hu i),hf]
    exact h e i
  obtain ⟨x,hx⟩ := assemble u hu f hfix
  refine ⟨x,funext fun e => ?_⟩
  unfold encode
  rw [hx,hf]

theorem intertwine {C : Type} {c : I → C} {A : C → W → W} {X : W → W}
    (ha : ∀ b, (ambient (model I u hu)).alg.has (ScalarTerms.graph (A b)))
    (hx : ∀ i x, B i (X x) = A (c i) (B i x)) (x : W) (e : E) :
    a.encode (X x) e = A (c (p e)) (a.encode x e) := by
  unfold encode
  rw [hx,(a.charts _).natural _ (ha _)]

theorem reads {n : ℕ} [Module ℚ (V (Copies n) u hu)]
    {p : E → Copies n} (b : Allocation u hu p)
    {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) (v : J → V (Copies n) u hu) :
    v ∈ P ↔ ∀ e, (fun j => b.encode (v j) e) ∈ P := by
  rw [all_components u hu n hp v]
  have h := (raw n u hu).inside hp
  refine ⟨fun a e => ((b.charts (p e)).read h _).mp (a (p e)) ⟨e,rfl⟩,?_⟩
  intro a i
  apply ((b.charts i).read h _).mpr
  rintro ⟨e,rfl⟩
  exact a e

#print axioms exists_of_surjective
#print axioms inj
#print axioms fixed
#print axioms onto_fixed
#print axioms intertwine
#print axioms reads

end Allocation
end Graviterra.Gaussian.Cycle
end
