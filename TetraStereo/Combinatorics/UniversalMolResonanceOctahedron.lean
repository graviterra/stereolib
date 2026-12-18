import TetraStereo.Combinatorics.UniversalMolResonanceTetrahedron

/-!
# Eight edge matchings in the V₆ molecular magnet model

Labels 0,1,2,3,4,5 are 1A,2A,3A,1B,2B,3B.
The list transcribes the exchange terms of Kowalewska and Szałowski,
JMMM 496 (2020) 165933, equation (1). Exchange paths are edges
of the spin Hamiltonian, not assertions of direct V–V bonds.
The same abstract graph describes the Rh₆ skeleton of Rh₆(CO)₁₆.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

abbrev Site := Fin 6
abbrev Edge := Site × Site
abbrev Matching := Edge × Edge × Edge
abbrev Cycle := Fin 4
abbrev Config := Site → Bool

def strong : List Edge := [(0,1),(0,2),(3,4),(3,5)]
def base : List Edge := [(1,2),(4,5)]
def weak : List Edge := [(0,4),(0,5),(1,3),(1,5),(2,3),(2,4)]
def model := strong ++ base ++ weak

def key (a b : Site) : Edge := (min a b, max a b)
theorem topology : ∀ i j : Site, key i j ∈ model ↔ i.val % 3 ≠ j.val % 3 := by
  decide +kernel

theorem triangles : ∀ i j : Site, key i j ∈ model →
    ∃ k, key i k ∈ model ∧ key j k ∈ model := by decide +kernel

def pos : Cycle → Matching :=
  ![((0,1),(2,3),(4,5)), ((0,1),(2,4),(3,5)), ((0,2),(1,3),(4,5)), ((0,4),(1,5),(2,3))]
def neg : Cycle → Matching :=
  ![((0,5),(1,2),(3,4)), ((0,2),(1,5),(3,4)), ((0,4),(1,2),(3,5)), ((0,5),(1,3),(2,4))]

def edges (m : Matching) := [m.1,m.2.1,m.2.2]
def available (E : List Edge) (m : Matching) := (edges m).all fun e => E.contains e

def canonical (m : Matching) : Bool :=
  let ((a,b),(c,d),(e,f)) := m
  decide (a < b ∧ a < c ∧ c < d ∧ c < e ∧ e < f ∧ [a,b,c,d,e,f].Nodup) &&
    available model m

theorem valid : (∀ i, canonical (pos i) ∧ canonical (neg i)) ∧
    ((List.finRange 4).map pos ++ (List.finRange 4).map neg).Nodup := by decide +kernel

/-- In increasing canonical order the smallest endpoint must be 0. -/
theorem first (m : Matching) (h : canonical m) : m.1.1 = 0 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := m
  simp only [canonical,Bool.and_eq_true,decide_eq_true_eq] at h
  have nodup := h.1.2.2.2.2.2
  have all : [a,b,c,d,e,f].toFinset = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [List.toFinset_card_of_nodup nodup]
      simp)
  have h0 : (0 : Site) ∈ [a,b,c,d,e,f] := by
    rw [← List.mem_toFinset,all]
    exact Finset.mem_univ _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
  change a = 0
  obtain ⟨⟨ab,ac,cd,ce,ef,_⟩,_⟩ := h
  simp only [Fin.lt_def,Fin.ext_iff,Fin.val_zero] at h0 ab ac cd ce ef ⊢
  omega

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
theorem exhaustive : ∀ b c d e f : Site, canonical ((0,b),(c,d),(e,f)) →
    ∃ i, ((0,b),(c,d),(e,f)) = pos i ∨ ((0,b),(c,d),(e,f)) = neg i := by
  decide +kernel

def walk : Cycle → (Site × Site × Site × Site × Site × Site) :=
  ![(0,1,2,3,4,5),(0,1,5,3,4,2),(0,2,1,3,5,4),(0,4,2,3,1,5)]

def alternate (i : Cycle) : Bool :=
  let (a,b,c,d,e,f) := walk i
  decide [a,b,c,d,e,f].Nodup &&
    [key a b,key c d,key e f].all (edges (pos i)).contains &&
    [key b c,key d e,key f a].all (edges (neg i)).contains

theorem hamilton : ∀ i, alternate i := by decide +kernel

def amp (m : Matching) (s : Config) : ℤ :=
  let p := fun e : Edge => bracket (s e.1) (s e.2)
  p m.1 * p m.2.1 * p m.2.2

def delta (i : Cycle) (s : Config) := amp (pos i) s - amp (neg i) s
def n (s : Config) (i j : Site) : ℤ := (s i).toNat + (s j).toNat
def vandermonde (s : Config) :=
  let a := n s 0 3
  let b := n s 1 4
  let c := n s 2 5
  (a-b)*(a-c)*(b-c)

set_option maxHeartbeats 2000000 in
theorem opposite : ∀ i s, 2 * delta i s = vandermonde s := by decide +kernel

theorem common (i j : Cycle) : delta i = delta j := by
  funext s
  have := (opposite i s).trans (opposite j s).symm
  omega

theorem live : ∀ i, delta i ![false,false,true,false,true,true] = -1 := by decide +kernel

assert_kernel_only topology
assert_kernel_only triangles
assert_kernel_only valid
assert_kernel_only first
assert_kernel_only exhaustive
assert_kernel_only hamilton
assert_kernel_only opposite
assert_kernel_only common
assert_kernel_only live
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
