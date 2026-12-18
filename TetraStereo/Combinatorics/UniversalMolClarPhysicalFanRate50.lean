import TetraStereo.Combinatorics.UniversalMolClarPhysicalFanPairs50

/-! # The exact size of a star of individually failing settings

Every spoke fails even after Z. Any two different spokes recover
all X/Z readings together. Giving the Z data too, or allowing
complete conditional pair tomography, does not increase the
maximum possible number of spokes.
-/
namespace TetraStereo.Clar.Physical.Tile.Fan
open Finset Quantum Patch50
open scoped Classical
noncomputable section

def Observed (full : Bool) {r s : ℕ} (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s)
    (i j : Site) := if full then Unseen A B i j else Probe.Joint A B i j

def Enough (base full : Bool) (i j k : Site) :=
  ∀ r s (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s),
    Support.Drawn G.edge A → read A eye = 1 → Support.Drawn G.edge B → read B eye = 1 →
    (base = true → SameZ A B) → Observed full A B i j → Observed full A B i k → Tables A B

def Star (base full : Bool) (i : Site) (n : ℕ) :=
  ∃ f : Fin n → Site, Function.Injective f ∧
    (∀ k, i ≠ f k ∧ ¬SufficientPair G.edge i (f k)) ∧
    ∀ k l, k ≠ l → Enough base full i (f k) (f l)

variable {i j : Site} {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}
  {base full : Bool}

theorem Observed.joint (h : i ≠ j) (m : Observed full A B i j) : Probe.Joint A B i j := by
  rw [Observed] at m
  split at m
  · exact m.joint h
  exact m

theorem actual (base full : Bool) (i : Site) : Star base full i (rate i) := by
  refine ⟨leaf i,injective i,fun k => ⟨(certified i k).1,forbidden i k⟩,?_⟩
  intro k l u r s A B ha ma hb mb _ x y
  exact recovers_all ha ma hb mb u (x.joint (certified i k).1) (y.joint (certified i l).1)

theorem shadow {t : Fin 7} (h : i ≠ j) (d : Probe.Joint (first t) (second t) i j) :
    Observed full (realFirst t) (realSecond t) i j := by
  obtain ⟨a,_,b,_,e,_⟩ := different t
  have g : Unseen (realFirst t) (realSecond t) i j := Probe.conditional h a b e d
  rw [Observed]
  split
  · exact g
  exact g.joint h

theorem upper {n : ℕ} (s : Star base full i n) : n ≤ rate i := by
  obtain ⟨f,_,m,g⟩ := s
  choose w p using fun k => obstruction (m k).1 (m k).2
  have d : Function.Injective w := by
    intro k l e
    by_contra x
    have y := p l
    rw [←e] at y
    obtain ⟨a,ma,b,mb,z,u⟩ := (comparison (guard i (w k))).1
    exact u (g k l x _ _ _ _ a ma b mb (fun _ => z)
      (shadow (m k).1 (p k)) (shadow (m l).1 y))
  simpa using Fintype.card_le_of_injective w d

theorem sharp (base full : Bool) (i : Site) :
    IsGreatest {n | Star base full i n} (rate i) :=
  ⟨actual base full i,fun _ s => upper s⟩

theorem six (base full : Bool) : IsGreatest {n | ∃ i, Star base full i n} 6 := by
  refine ⟨⟨.inr 13,?_⟩,?_⟩
  · exact ((max (.inr 13)).2.mpr (.inl rfl)) ▸ actual base full (.inr 13)
  rintro n ⟨i,g⟩
  exact (upper g).trans (max i).1

theorem centers (base full : Bool) (i : Site) :
    Star base full i 6 ↔ i = .inr 13 ∨ i = .inl 16 := by
  rw [←(max i).2]
  exact ⟨fun s => le_antisymm (max i).1 (upper s),fun e => e ▸ actual base full i⟩

assert_kernel_only actual
assert_kernel_only upper
assert_kernel_only sharp
assert_kernel_only six
assert_kernel_only centers
end
end TetraStereo.Clar.Physical.Tile.Fan
