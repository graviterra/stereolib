import TetraStereo.Combinatorics.UniversalMolClarTrioOccupancy

/-! # Propagating the vanishing tag-zero slice across the singular branch -/
namespace TetraStereo.Clar.Trio
open Finset Four
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {c : Chart E} {S : Finset (Pair E)} {v u a b : I} {A : Pair E → ℂ}

def part (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ)
    (v b : I) (t : Fin 4) (z : Bits I) :=
  ∑ d ∈ S with t = tag d v b, A d * ordered (edge c z) d

theorem separate (k : Local c S v u a b) (ne : S.Nonempty)
    (zero : ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0)
    (z : Bits I) (h : z (.inl a) = z (.inr u) ∨
      ∃ t : Fin 3, part c S A v b t.castSucc z = 0) (t : Fin 4) :
    part c S A v b t z = 0 := by
  obtain ⟨y,off,sep⟩ := tests k z
  refine Trio.isolate (T := S) (fun d => tag d v b) (fun d => A d * ordered (edge c z) d) _
    (Oblique.value_ne (edge_ne c z) v u a b) (right c v) _ _ h ?_ t
  intro i
  obtain ⟨s,ns,eq⟩ := rescale k.k ne (edge_ne c z) (edge_ne c (y i)) (off i)
  apply mul_left_cancel₀ ns
  rw [mul_zero,mul_sum,←zero (y i)]
  apply sum_congr rfl
  intro d hd
  rw [eq _ hd,sep]
  ring

theorem split (k : Local c S v u a b) (ne : S.Nonempty)
    (zero : ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0)
    (t : Fin 4) (z : Bits I) : part c S A v b t z = 0 := by
  apply separate k ne zero
  right
  have absent (m : Fin 4) (f : ¬∃ d ∈ S, tag d v b = m) : part c S A v b m z = 0 := by
    unfold part
    exact sum_eq_zero fun d hd => (f ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2.symm⟩).elim
  by_cases r : ∃ e ∈ S, tag e v b = 1
  case neg => exact ⟨1,absent _ r⟩
  by_cases s : ∃ f ∈ S, tag f v b = 2
  case neg => exact ⟨2,absent _ s⟩
  obtain ⟨e,he,te⟩ := r
  obtain ⟨f,hf,tf⟩ := s
  refine ⟨0,?_⟩
  change part c S A v b 0 z = 0
  obtain ⟨y,left,right,g,ng,eq⟩ := change_a c z a v (z (.inr u))
  have yy := separate k ne zero y (.inl (left.trans (right u).symm)) 0
  apply mul_left_cancel₀ ng
  rw [mul_zero,←yy,part,part,mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨mem,td⟩ := mem_filter.mp hd
  obtain ⟨l,r⟩ := occupied k he te hf tf mem td.symm
  rw [eq d l r,mul_left_comm]

theorem independent (c : Chart E) (zero : ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0) :
    ∀ d ∈ S, A d = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd
    by_cases big : 1 < S.card
    · obtain ⟨v,u,a,b,k,varies⟩ := Trio.corner c big
      let T := S.filter fun e => tag d v b = tag e v b
      have ss : T ⊂ S := by
        obtain ⟨m,hm,n,hn,diff⟩ := varies
        rw [combined_eq,combined_eq] at diff
        by_cases l : tag d v b = tag m v b
        · exact filter_ssubset.mpr ⟨n,hn,fun g => diff (congrArg Fin.val (l.symm.trans g))⟩
        exact filter_ssubset.mpr ⟨m,hm,l⟩
      exact ih T ss (split k ⟨_,hd⟩ zero _) d (mem_filter.mpr ⟨hd,rfl⟩)
    have eq := zero (fun _ => false)
    rw [sum_eq_single_of_mem d hd] at eq
    · exact (mul_eq_zero.mp eq).resolve_right (ordered_ne (edge_ne _ _) _)
    intro e he n
    exact (big (one_lt_card.mpr ⟨e,he,d,hd,n⟩)).elim

theorem full (c : Chart E) (zero : ∀ z, ∑ d, A d * ordered (edge c z) d = 0) : A = 0 :=
  funext fun d => independent c zero d (mem_univ _)

assert_kernel_only split
assert_kernel_only independent
assert_kernel_only full

end
end TetraStereo.Clar.Trio
