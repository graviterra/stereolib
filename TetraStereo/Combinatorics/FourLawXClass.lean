import TetraStereo.Combinatorics.FourLawXOrigins

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

def Related (a b : ZMod p) (x : Word p) :=
  ∃ d : ZMod p, d ≠ 0 ∧ rotate (origin x a) d = origin x b

/-- All roots without a nonidentity dilation yield a single class
of presentations after changing the unit step. -/
def SingleClass (x : Word p) :=
  ∀ a ∈ ones x, ∀ b ∈ ones x, ¬ Periodic (origin x a) →
    ¬ Periodic (origin x b) → Related a b x

theorem present {a : ZMod p} (ha : a ∈ ones x) : origin x a ∈ blocks x := by
  exact blocks_spec.mpr ⟨⟨(1,a),rfl⟩,by simpa [origin,step] using (mem_filter.mp ha).2⟩

theorem factor (h : b ∈ blocks x) :
    ∃ a ∈ ones x, ∃ d : ZMod p, d ≠ 0 ∧ rotate (origin x a) d = b := by
  obtain ⟨⟨⟨d,a⟩,rfl⟩,h0⟩ := blocks_spec.mp h
  simp only [place,step,zero_mul,add_zero] at h0
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,h0⟩,d.val,d.ne_zero,
    by funext i;simp [rotate,origin,place,step]⟩

theorem scale_periodic (h : Periodic b) (u : ZMod p) : Periodic (rotate b u) := by
  obtain ⟨d,ne,nd,e⟩ := h
  refine ⟨d,ne,nd,?_⟩
  funext i
  simpa only [rotate,mul_right_comm i u d] using congrFun e (i*u)

theorem selection (hp : Odd p) (h : Good b) : ¬ Periodic b := by
  obtain ⟨f,_,pos,_,stop⟩ := isolate hp h
  exact fun w => pos (stop b w)

/-- The selector annuls every presentation with nontrivial
rooted symmetry as well as all the other choices of direction. -/
theorem exact_family (hp : Odd p) (h : SingleClass x)
    (lo : 4 ≤ (ones x).card) (hi : (ones x).card < p) :
    ∃ b ∈ blocks x, ∃ f : Scalar p, Order raw 2 f ∧ f b ≠ 0 ∧
      ∀ z ∈ blocks x, z ≠ b → f z = 0 := by
  obtain ⟨a,ha,g⟩ := some_origin lo hi
  obtain ⟨f,o,pos,zero,stop⟩ := isolate hp g
  refine ⟨_,present ha,f,o,pos,?_⟩
  intro z hz ne
  obtain ⟨b,hb,d,hd,rfl⟩ := factor hz
  by_cases q : Periodic (origin x b)
  · exact stop _ (scale_periodic q d)
  obtain ⟨u,hu,e⟩ := h a ha b hb (selection hp g) q
  have rot : rotate (origin x b) d = rotate (origin x a) (d*u) := by
    rw [← e]
    funext i;simp [rotate,mul_assoc]
  rw [rot] at ne ⊢
  exact zero _ (mul_ne_zero hd hu) fun eq => ne (by rw [eq];funext i;simp [rotate])

theorem homogeneous (hp : Odd p) (h : SingleClass x)
    (lo : 4 ≤ (ones x).card) (hi : (ones x).card < p) : Wins x := by
  obtain ⟨_,hb,_,o,pos,no⟩ := exact_family hp h lo hi
  exact exact_fit hb o pos no

assert_kernel_only exact_family
assert_kernel_only homogeneous
#print axioms homogeneous

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
