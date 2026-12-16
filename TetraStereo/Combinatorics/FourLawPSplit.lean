import TetraStereo.Combinatorics.FourLawPMixed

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

def block (z : G → ℤ) (L : List G) (a : G) := (L.map (fun t => z (a+t))).prod

omit [Fintype G] in
theorem head_mul (z : G → ℤ) (a t : G) (L : List G) :
    block z (t::L) a = z (a+t) * block z L a := rfl

def pair (F B : G → ℤ) (C : H → ℤ) (e : ℤ) (a : G × H) (i : Bool) :=
  if i then e * B a.1 * C a.2 else F a.1

omit [Fintype G] [Fintype H] in
theorem split (F B : G → ℤ) (C : H → ℤ)
    (char : ∀ u v, B (u+v) = B u * B v)
    (L : List ((G × H) × Bool)) :
    ∃ (M : List G) (N : List H) (d : ℤ), M.length + N.length = L.length ∧
      ∀ (e : ℤ) (u : G) (v : H),
        (L.map (fun t => pair F B C e ((u,v)+t.1) t.2)).prod =
        e ^ N.length * d * (block F M u * B u ^ N.length) * block C N v := by
  induction L with
  | nil => exact ⟨[],[],1,rfl,by simp [block]⟩
  | cons t L ih =>
    obtain ⟨M,N,d,h,ih⟩ := ih
    rcases t with ⟨⟨a,b⟩,_|_⟩
    · refine ⟨a::M,N,d,by simp;omega,fun e u v => ?_⟩
      rw [List.map_cons,List.prod_cons,ih,head_mul]
      simp only [pair,Prod.fst_add,Bool.false_eq_true,↓reduceIte]
      ring
    refine ⟨M,b::N,B a*d,by simp;omega,fun e u v => ?_⟩
    rw [List.map_cons,List.prod_cons,ih,head_mul,List.length_cons,pow_succ,pow_succ]
    simp only [pair,Prod.fst_add,Prod.snd_add,↓reduceIte,char]
    ring

def imagePair (F B : G → ℤ) (C : H → ℤ) (e : ℤ) (a : G × H) (i : Bool) : ℂ :=
  pair F B C e a i

/-- An odd number of second-channel readings must be at least three to
survive the zero mean. The remaining budget tests a twisted correlation. -/
theorem split_deck (F B : G → ℤ) (C : H → ℤ)
    (char : ∀ u v, B (u+v) = B u * B v) (sq : ∀ u, B u ^ 2 = 1)
    (zero : ∑ v, C v = 0)
    (vanish : ∀ M : List G, M.length + 3 ≤ k → ∑ u, block F M u * B u = 0) :
    Deck k (imagePair F B C 1) (imagePair F B C (-1)) := by
  intro L hk
  obtain ⟨M,N,d,h,e⟩ := split F B C char L
  have form (r : ℤ) : ∑ a, (L.map (fun t => imagePair F B C r (a+t.1) t.2)).prod =
      ((r ^ N.length * d * (∑ u, block F M u * B u ^ N.length) * ∑ v, block C N v : ℤ) : ℂ) := by
    have he : ∑ a, (L.map (fun t => pair F B C r (a+t.1) t.2)).prod =
        r ^ N.length * d * (∑ u, block F M u * B u ^ N.length) * ∑ v, block C N v := by
      rw [Fintype.sum_prod_type,mul_sum _ _ (r ^ N.length * d),sum_mul]
      exact sum_congr rfl (fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => e r u v)
    rw [← he]
    simp [imagePair,Int.cast_sum,Int.cast_list_prod,List.map_map,Function.comp_def]
  rw [form,form]
  rcases Nat.even_or_odd N.length with ev|⟨j,hj⟩
  · rw [ev.neg_pow]
  by_cases small : N.length < 3
  · obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show N.length = 1 by omega)
    have z : ∑ w, block C [v] w = 0 := by
      simp only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact (Equiv.sum_comp (Equiv.addRight v) C).trans zero
    simp [z]
  have b (u) : B u ^ N.length = B u := by rw [hj,pow_succ,pow_mul,sq,one_pow,one_mul]
  simp only [b,vanish M (by omega),mul_zero,zero_mul]

assert_kernel_only split_deck

end Witness

end Spectral

end Law

end
end TetraStereo.Four
