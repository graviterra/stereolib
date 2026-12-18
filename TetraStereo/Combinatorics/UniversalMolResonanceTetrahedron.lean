import TetraStereo.Combinatorics.UniversalMolResonancePhosphorus

/-!
# A signed ambiguity on the six edges of a tetrahedron

Use the physical bit convention on both ends, smaller index first.
A common factor 1/2 normalizes each two-singlet product.
The four-site result allows nonbipartite graphs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin

def bracket (a b : Bool) : ℤ :=
  if a = b then 0 else if a then -1 else 1

namespace Tetrahedron
abbrev Config := Site → Bool
abbrev Coeff := Fin 3 → ℝ

def prodAmp (i : Fin 3) (s : Config) : ℤ :=
  let (e,f) := pairing i
  bracket (s e.1) (s e.2) * bracket (s f.1) (s f.2)

/-- 02|13 = 01|23 + 03|12, including the relative signs. -/
theorem recouple : ∀ s, prodAmp 1 s = prodAmp 0 s + prodAmp 2 s := by decide +kernel

/-- Twice the normalized dimer state's coefficients in the indicated
ket order, as in Zaharko et al., PRB 77, 224408, p. 1. -/
def twicePsi (s : Config) : ℤ :=
  if s = ![false,false,true,true] ∨ s = ![true,true,false,false] then 1
  else if s = ![false,true,true,false] ∨ s = ![true,false,false,true] then -1
  else 0

theorem dimer : ∀ s, prodAmp 1 s = twicePsi s := by decide +kernel

noncomputable section

def spin (a : Coeff) (s : Config) : ℝ :=
  a 0 * prodAmp 0 s + a 1 * prodAmp 1 s + a 2 * prodAmp 2 s

theorem same_iff (a b : Coeff) : spin a = spin b ↔
    ∃ t : ℝ, b 0 = a 0 + t ∧ b 1 = a 1 - t ∧ b 2 = a 2 + t := by
  constructor
  · intro eq
    have h := congrFun eq ![false,true,true,false]
    have g := congrFun eq ![false,false,true,true]
    change a 0 * ((-1 : ℤ) : ℝ) + a 1 * ((-1 : ℤ) : ℝ) + a 2 * ((0 : ℤ) : ℝ) =
      b 0 * ((-1 : ℤ) : ℝ) + b 1 * ((-1 : ℤ) : ℝ) + b 2 * ((0 : ℤ) : ℝ) at h
    change a 0 * ((0 : ℤ) : ℝ) + a 1 * ((1 : ℤ) : ℝ) + a 2 * ((1 : ℤ) : ℝ) =
      b 0 * ((0 : ℤ) : ℝ) + b 1 * ((1 : ℤ) : ℝ) + b 2 * ((1 : ℤ) : ℝ) at g
    norm_num at h g
    exact ⟨a 1 - b 1,by linarith,by ring,by linarith⟩
  rintro ⟨t,x,y,z⟩
  funext s
  simp only [spin,x,y,z,recouple s,Int.cast_add]
  ring

def uses (E : List Edge) (a : Coeff) := ∀ i, a i ≠ 0 → allowed E i

def Ambiguous (E : List Edge) : Prop :=
  ∃ a b, uses E a ∧ uses E b ∧ a ≠ b ∧ spin a = spin b ∧ spin a ≠ 0

theorem full (E : List Edge) (ok : ∀ i, allowed E i) : Ambiguous E := by
  refine ⟨![0,1,0],![1,0,1],fun i _ => ok i,fun i _ => ok i,?_,?_,?_⟩
  · intro eq
    simpa using congrFun eq 0
  · apply (same_iff ..).mpr
    refine ⟨1,?_⟩
    change (1:ℝ) = 0 + 1 ∧ (0:ℝ) = 1 - 1 ∧ (1:ℝ) = 0 + 1
    norm_num
  · intro eq
    have h := congrFun eq ![false,false,true,true]
    change (0 : ℝ) * ((0 : ℤ) : ℝ) + 1 * ((1 : ℤ) : ℝ) + 0 * ((1 : ℤ) : ℝ) = 0 at h
    norm_num at h

/-- Necessary and sufficient on four labelled sites. Removing any
one of the six edges rules out ambiguity even for signed coefficients. -/
theorem criterion (E : List Edge) : Ambiguous E ↔ ∀ e ∈ bonds, e ∈ E := by
  rw [← available_iff]
  refine ⟨?_,full E⟩
  rintro ⟨a,b,ha,hb,ne,eq,_⟩ i
  obtain ⟨t,x,y,z⟩ := (same_iff ..).mp eq
  have nz : t ≠ 0 := by
    intro e
    apply ne
    funext j
    fin_cases j <;> simp [x,y,z,e]
  by_contra no
  have u := not_not.mp (mt (ha i) no)
  have v := not_not.mp (mt (hb i) no)
  apply nz
  fin_cases i <;> simp at u v <;> linarith

theorem phosphorus : Ambiguous (skeleton source) := by
  rw [parsed,criterion]
  exact fun _ h => h

theorem deletion (e : Edge) (he : e ∈ skeleton source) :
    ¬ Ambiguous ((skeleton source).filter (· != e)) := by
  rw [parsed] at he ⊢
  intro h
  have := (criterion _).mp h e he
  simp at this

assert_kernel_only recouple
assert_kernel_only dimer
assert_kernel_only same_iff
assert_kernel_only full
assert_kernel_only criterion
assert_kernel_only phosphorus
assert_kernel_only deletion
end
end Tetrahedron
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
