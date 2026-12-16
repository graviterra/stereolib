import TetraStereo.Combinatorics.FourLawPSix

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {H : Type} [AddCommGroup H] [Fintype H]

theorem balance (φ : G →+ H) (onto : Function.Surjective φ) (f : H → ℂ) :
    (Fintype.card H : ℂ) * ∑ a, f (φ a) = (Fintype.card G : ℂ) * ∑ b, f b := by
  have shift (b : H) : ∑ a, f (φ a + b) = ∑ a, f (φ a) := by
    obtain ⟨c,rfl⟩ := onto b
    simp_rw [← map_add]
    exact Equiv.sum_comp (Equiv.addRight c) (fun a => f (φ a))
  have shift' (a : G) : ∑ b, f (φ a + b) = ∑ b, f b :=
    Equiv.sum_comp (Equiv.addLeft (φ a)) f
  have e := sum_comm (s := univ) (t := univ) (f := fun b a => f (φ a + b))
  simpa only [shift,shift',sum_const,card_univ,nsmul_eq_mul] using e

/-- Pullback across a quotient preserves every collision, including
non-equivalence under translations. -/
theorem pull_collision (φ : G →+ H) (onto : Function.Surjective φ)
    (bad : Collision H k) : Collision G k := by
  obtain ⟨x,y,hx,hy,eq,ne⟩ := bad
  refine ⟨x ∘ φ,y ∘ φ,fun a => hx (φ a),fun a => hy (φ a),?_,?_⟩
  · intro L h
    let T := L.map (fun z => (φ z.1,z.2))
    have bridge (x : H → Unit → ℂ) :
        (Fintype.card H : ℂ) * ∑ a, (L.map (fun t => (x ∘ φ) (a+t.1) t.2)).prod =
        (Fintype.card G : ℂ) * ∑ b, (T.map (fun t => x (b+t.1) t.2)).prod := by
      simpa [T,List.map_map,Function.comp_def] using
        balance φ onto (fun b => (T.map (fun t => x (b+t.1) t.2)).prod)
    have pos : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    apply mul_left_cancel₀ pos
    rw [bridge,bridge,eq T (by simpa [T] using h)]
  rintro ⟨a,ha⟩
  apply ne
  refine ⟨φ a,?_⟩
  funext b
  obtain ⟨u,rfl⟩ := onto b
  rw [← map_add]
  exact congrFun ha u

theorem cyclic_pull [IsAddCyclic G] (h : n ∣ Fintype.card G)
    (bad : Collision (ZMod n) k) : Collision G k := by
  let e := (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).symm
  have dvd : n ∣ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  exact pull_collision ((ZMod.castHom dvd (ZMod n)).toAddMonoidHom.comp e.toAddMonoidHom)
    ((ZMod.castHom_surjective dvd).comp e.surjective) bad

theorem step_collision (p : ℕ) [Fact p.Prime] (h : 6 ∣ p-1) :
    Collision (Steps p) 5 := by
  apply cyclic_pull _ Witness.six_collision
  unfold Steps
  rwa [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]

assert_kernel_only step_collision

end Spectral

end Law

end
end TetraStereo.Four
