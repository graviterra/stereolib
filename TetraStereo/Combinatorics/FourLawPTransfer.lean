import TetraStereo.Combinatorics.FourLawPDouble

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

namespace Witness
variable {H : Type} [AddCommGroup H] [Fintype H]

theorem pull_obstruction (φ : G →+ H) (onto : Function.Surjective φ)
    (bad : Obstruction H k) : Obstruction G k := by
  obtain ⟨x,y,hx,hy,eq,ne⟩ := bad
  refine ⟨x ∘ φ,y ∘ φ,fun a => hx (φ a),fun a => hy (φ a),?_,?_⟩
  · intro L h
    let T := L.map (fun z => (φ z.1,z.2))
    have bridge (x : H → Bool → ℂ) :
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

theorem cyclic_obstruction [IsAddCyclic G] (h : n ∣ Fintype.card G)
    (bad : Obstruction (ZMod n) k) : Obstruction G k := by
  let e := (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).symm
  have dvd : n ∣ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  exact pull_obstruction ((ZMod.castHom dvd (ZMod n)).toAddMonoidHom.comp e.toAddMonoidHom)
    ((ZMod.castHom_surjective dvd).comp e.surjective) bad


theorem lower_five [IsAddCyclic G] (h : 4*n ∣ Fintype.card G) (hn : 3 ≤ n)
    (odd : Odd n) : Obstruction G 4 := by
  have co : Nat.Coprime 4 n := by
    have t := Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬2 ∣ n by obtain ⟨i,hi⟩ := odd;omega)
    exact t.pow_left 2
  let e := (ZMod.chineseRemainder co).toAddEquiv
  exact cyclic_obstruction h (pull_obstruction e.toAddMonoidHom e.surjective (four_times hn))

theorem lower_six [IsAddCyclic G] [NeZero q] (h : 2*q*n ∣ Fintype.card G)
    (hn : 3 ≤ n) (hq : 3 ≤ q) (on' : Odd n) (oq : Odd q) (cop : q.Coprime n) :
    Obstruction G 5 := by
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ q by obtain ⟨i,hi⟩ := oq;omega)
  have co' : Nat.Coprime (2*q) n := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨i,hi⟩ := on';omega),cop⟩
  let e := (ZMod.chineseRemainder co').toAddEquiv.trans
    ((ZMod.chineseRemainder co).toAddEquiv.prodCongr (AddEquiv.refl (ZMod n)))
  exact cyclic_obstruction h (pull_obstruction e.toAddMonoidHom e.surjective (two_odd hn hq))

assert_kernel_only lower_five
assert_kernel_only lower_six

end Witness

end Spectral

end Law

end
end TetraStereo.Four
