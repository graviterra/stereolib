import TetraStereo.Combinatorics.UniversalEnergyScaleMin

/-!
# Finding a scale at which the component test is exact

Good balls around different pairs need not have the same centre or
radius. The formula checks the uniform implication for all close pairs,
including those far from the two requested endpoints.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

def goodF (c : α → σ) (r : σ) : Formula σ :=
  .and (memF D p a c r) (.and (.lt 0 (.var r))
    (everyF [()] r (((.lt 0 (.var (.inl ())) : Formula (Unit ⊕ σ)).and
      (.lt (.var (.inl ())) (.var (.inr r)))).imp
        (minimumF xs D p a (Sum.inr ∘ c) (.inl ())).not)))

def sharedF (u v : α → σ) (t : σ) : Formula σ :=
  someF xs t (someF [()] (.inr t)
    (.and (goodF xs D p a (Sum.inr ∘ Sum.inl) (.inl ()))
      (.and (ltF xs (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ u) (.var (.inl ())))
        (ltF xs (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ v) (.var (.inl ()))))))

def uniformF (ε : ℚ) : Formula Unit :=
  everyF xs () (everyF xs (.inr ())
    ((memF D p a (Sum.inr ∘ Sum.inl) (.inr (.inr ()))).imp
      ((memF D p a Sum.inl (.inr (.inr ()))).imp
        ((ltF xs (Sum.inr ∘ Sum.inl) Sum.inl (.rat (2*ε))).imp
          (sharedF xs D p a (Sum.inr ∘ Sum.inl) Sum.inl (.inr (.inr ())))))))

def cert (ε : ℚ) := (uniformF xs D p a ε).check (fun _ => 0)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem goodF_iff (c : α → σ) (r : σ) (ρ : σ → ℝ) :
    (goodF xs D p a c r).Holds ρ ↔ GoodBall (below D p a) (ρ ∘ c) (ρ r) := by
  simp only [goodF,Formula.Holds,memF_iff,Expr.eval,Nat.cast_zero,Rat.cast_zero,
    everyF_iff [()] (by simp),Formula.holds_imp,Sum.elim_inl,Sum.elim_inr,GoodBall]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h w hw pos lt hm
    let t : Unit → ℝ := fun _ => dist (ρ ∘ c) w
    apply h t ⟨pos,lt⟩
    exact (minimumF_iff xs D p a full (Sum.inr ∘ c) (.inl ()) (Sum.elim t ρ) pos).mpr
      ⟨w,hw,rfl,hm⟩
  intro h t ht hv
  obtain ⟨w,hw,eq,hm⟩ :=
    (minimumF_iff xs D p a full (Sum.inr ∘ c) (.inl ()) (Sum.elim t ρ) ht.1).mp hv
  exact h w hw (lt_of_lt_of_eq ht.1 eq.symm) (eq.trans_lt ht.2) hm

theorem sharedF_iff (u v : α → σ) (t : σ) (ρ : σ → ℝ) :
    (sharedF xs D p a u v t).Holds ρ ↔
      ∃ y r, GoodBall (below D p a) y r ∧ dist y (ρ ∘ u) < r ∧ dist y (ρ ∘ v) < r := by
  rw [sharedF,someF_iff _ full]
  apply exists_congr
  intro y
  rw [someF_iff [()] (by simp)]
  have pair (s : Unit → ℝ) :
      GoodBall (below D p a) y (s ()) →
      ∀ z : α → σ,
      (ltF xs (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ z) (.var (.inl ()))).Holds
        (Sum.elim s (Sum.elim y ρ)) ↔ dist y (ρ ∘ z) < s () :=
    fun hg _ => ltF_iff xs full _ _ (Expr.var (Sum.inl ())) (Sum.elim s (Sum.elim y ρ)) hg.2.1
  simp only [Formula.Holds,goodF_iff xs D p a full]
  constructor
  · rintro ⟨s,hg,hu,hv⟩
    exact ⟨s (),hg,(pair s hg u).mp hu,(pair s hg v).mp hv⟩
  rintro ⟨r,hg,hu,hv⟩
  exact ⟨fun _ => r,hg,(pair (fun _ => r) hg u).mpr hu,(pair (fun _ => r) hg v).mpr hv⟩

theorem cert_iff (ε : ℚ) (he : 0 < ε) :
    cert xs D p a ε = true ↔ Reliable (below D p a) ε := by
  simp only [cert,Formula.check_iff,uniformF,everyF_iff xs full,Formula.holds_imp,
    memF_iff,sharedF_iff xs D p a full]
  have pos : (0:ℝ) < ↑(2*ε) := by positivity
  simp only [ltF_iff xs full _ _ (Expr.rat (2*ε)) _ pos,Expr.eval,Rat.cast_mul,
    Rat.cast_ofNat]
  exact ⟨fun h u hu v hv => h u v hu hv,fun h u v hu hv => h u hu v hv⟩

theorem exists_cert (hc : IsCompact (below D p a)) :
    ∃ n : ℕ, cert xs D p a (1 / ((n : ℚ)+1)) = true := by
  obtain ⟨δ,hδ,h⟩ := exists_common_good_ball hc (all_good xs D p a full)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n,(cert_iff xs D p a full _ (by positivity)).mpr ?_⟩
  intro u hu v hv hd
  apply h u hu v hv
  push_cast at hd
  linarith only [hn,hd]

assert_kernel_only goodF_iff
assert_kernel_only cert_iff
assert_kernel_only exists_cert
end TetraStereo.Combinatorics.Universal.Energy.Scale
