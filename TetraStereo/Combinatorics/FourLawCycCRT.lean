import TetraStereo.Combinatorics.FourLawCycLocal

/-! Chinese remainder gluing of phase functions. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
noncomputable section
set_option maxHeartbeats 1200000

variable {n a b : ℕ} {F : ℕ → ℂ}

theorem power {r : ℂ} {u v : ℕ} (hr : r^n = 1) (h : u ≡ v [MOD n]) :
    r^u = r^v := by
  rw [← pow_mod_orderOf r u,← pow_mod_orderOf r v]
  exact congrArg (fun k : ℕ => r^k) (h.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hr))

private theorem lift_unit {t u : ℕ} (h : u.Coprime a)
    (x : t ≡ u [MOD a]) (y : t ≡ 1 [MOD b]) : t.Coprime (a*b) :=
  Nat.coprime_mul_iff_right.mpr ⟨x.gcd_eq.trans h,y.gcd_eq.trans (Nat.coprime_one_left _)⟩

/-- Vary the first factor, keeping every other coordinate at one. -/
private theorem restrict (h : Phases (a*b) F) (co : a.Coprime b)
    (A : ℕ → ℕ) (aa : ∀ j, A j ≡ j [MOD a]) (ab : ∀ j, A j ≡ 1 [MOD b]) :
    Phases a (fun j => F (A j)) := by
  have per {u v : ℕ} (ha : u ≡ v [MOD a]) (hb : u ≡ v [MOD b]) : F u = F v :=
    h.periodic ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨ha,hb⟩)
  have live {u : ℕ} (hu : u.Coprime a) := lift_unit hu (aa u) (ab u)
  constructor
  · intro u v eq
    exact per ((aa u).trans (eq.trans (aa v).symm)) ((ab u).trans (ab v).symm)
  · exact fun hu => h.live (live hu)
  · intro u v w hu hv hw mid
    exact h.midpoint (live hu) (live hv) (live hw)
      ((Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨((aa u).add (aa w)).trans (mid.trans ((aa v).add (aa v)).symm),
          ((ab u).add (ab w)).trans ((ab v).add (ab v)).symm⟩)
  intro u v r hu hv root eq
  have at1 : F (A 1) = F 1 := per (aa 1) (ab 1)
  change F (A u) = r * F (A 1) at eq
  rw [at1] at eq
  have e : F (A (u*v)) = F (A u*A v) := by
    apply per ((aa _).trans ((aa u).mul (aa v)).symm)
    simpa using (ab (u*v)).trans (by simpa using ((ab u).mul (ab v)).symm)
  rw [e,h.change (live hu) (live hv) (by rw [pow_mul,root,one_pow]) eq,power root (aa v)]

/-- On the units congruent to one modulo six, all phases differ from
a character by a single constant. No divisibility condition on n is needed. -/
theorem unit_phase (h : Phases n F) (hn : 0 < n) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ j : ℕ, (1+6*j).Coprime n → F (1+6*j) = c^(6*j) * F 1 := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing F with
  | zero => omega
  | one => exact ⟨1,by simp,fun j _ => by simp only [one_pow,one_mul]; exact h.periodic Nat.modEq_one⟩
  | prime_pow p k hp hk => exact prime_power h hp hk rfl
  | coprime a b ha hb co ia ib =>
    let A (j : ℕ) := (Nat.chineseRemainder co j 1).val
    let B (j : ℕ) := (Nat.chineseRemainder co 1 j).val
    have aa (j) : A j ≡ j [MOD a] := (Nat.chineseRemainder co j 1).property.1
    have ab (j) : A j ≡ 1 [MOD b] := (Nat.chineseRemainder co j 1).property.2
    have ba (j) : B j ≡ 1 [MOD a] := (Nat.chineseRemainder co 1 j).property.1
    have bb (j) : B j ≡ j [MOD b] := (Nat.chineseRemainder co 1 j).property.2
    have h' : Phases (b*a) F := by rwa [mul_comm]
    obtain ⟨c,hc,pc⟩ := ia (restrict h co A aa ab) (by omega)
    obtain ⟨d,hd,pd⟩ := ib (restrict h' co.symm B bb ba) (by omega)
    refine ⟨c*d,by rw [mul_pow,pow_mul,hc,mul_comm a b,pow_mul,hd,one_pow,one_pow,one_mul],
      fun j hj => ?_⟩
    let u := 1+6*j
    have per {v w : ℕ} (a' : v ≡ w [MOD a]) (b' : v ≡ w [MOD b]) : F v = F w :=
      h.periodic ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨a',b'⟩)
    obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp hj
    have pu : F (A u) = c^(6*j) * F 1 := (pc j ca).trans
      (congrArg _ (per (aa 1) (ab 1)))
    have qu : F (B u) = d^(6*j) * F 1 := (pd j cb).trans
      (congrArg _ (per (ba 1) (bb 1)))
    have au := lift_unit ca (aa u) (ab u)
    have bu : (B u).Coprime (a*b) := by rw [mul_comm]; exact lift_unit cb (bb u) (ba u)
    have eq : F (A u*B u) = F u := per
      (by simpa using (aa u).mul (ba u)) (by simpa using (ab u).mul (bb u))
    have m : (c^(6*j))^a = 1 := by rw [pow_right_comm,hc,one_pow]
    have e := h.change au bu (by rw [pow_mul,m,one_pow]) pu
    rw [eq,power m (ba u),pow_one,qu,← mul_assoc,← mul_pow] at e
    exact e

assert_kernel_only unit_phase

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
