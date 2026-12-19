import TetraStereo.Combinatorics.UniversalMolJointSlope
import TetraStereo.Combinatorics.UniversalMolJointEnvelope

/-!
# Finitely many derivatives and integer probes suffice

The atom can be singular along the entire graph. Differentiating until
the last vanishing derivative avoids any square-free assumption.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal

def tower : ℕ → Plane → List Plane
  | 0, _ => []
  | n+1, e => e :: tower n (diffAt 1 e)

abbrev Probe := Plane × ℕ

def samples (e : Plane) : List Probe := (List.range (e.degree+1)).map (fun i => (e,i))

def probes (f : Formula (Fin 2)) : List Probe :=
  (candidates f).flatMap fun e => (tower e.degree e).flatMap samples

theorem regular (x y : ℝ) (n : ℕ) (e : Plane) (le : e.degree ≤ n)
    (ne : ∃ b t : ℝ, e.eval ![b,t] ≠ 0)
    (h : ∀ b : ℝ, e.eval ![b,x+b*y] = 0) :
    ∃ a ∈ tower n e, (∀ b : ℝ, a.eval ![b,x+b*y] = 0) ∧
      ∃ b : ℝ, (diffAt 1 a).eval ![b,x+b*y] ≠ 0 := by
  induction n generalizing e with
  | zero =>
    obtain ⟨b,t,miss⟩ := transverse e x y ne h
    exact (miss (zero_degree 1 e (Nat.eq_zero_of_le_zero le) _)).elim
  | succ n ih =>
    rw [tower]
    by_cases hit : ∃ b : ℝ, (diffAt 1 e).eval ![b,x+b*y] ≠ 0
    · exact ⟨e,List.mem_cons_self,h,hit⟩
    push Not at hit
    obtain ⟨a,m,ok⟩ := ih (diffAt 1 e) (by have := degree_drop 1 e; omega)
      (transverse e x y ne h) hit
    exact ⟨a,List.mem_cons_of_mem _ m,ok⟩

theorem exists_probe {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) :
    ∃ p ∈ probes f, (∀ b : ℝ, p.1.eval ![b,x+b*y] = 0) ∧
      (diffAt 1 p.1).eval ![(p.2:ℝ),x+(p.2:ℝ)*y] ≠ 0 := by
  obtain ⟨e,mem,ne,h⟩ := envelope f x y hf
  obtain ⟨a,m,z,s⟩ := regular x y _ e le_rfl ne h
  obtain ⟨k,hk,nz⟩ := point_index _ _ _ s
  have bound := degree_drop 1 a
  refine ⟨(a,k),List.mem_flatMap.mpr ⟨e,mem,List.mem_flatMap.mpr ⟨a,m,?_⟩⟩,z,nz⟩
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩

assert_kernel_only regular
assert_kernel_only exists_probe
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
