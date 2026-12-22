import TetraStereo.Engine.RingRotorSplitProfileNewBlockSteady

/-!
# An exact test on clock sums for all actual switch locations and signs

A finite cover suffices. Every transition interval uses three blocks,
every remaining interval uses two, and the tests need only the sums at
their endpoints. There is no condition on the clock after the cuts.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block

variable {a : ℝ} {S : ℕ → ℝ} {N : Option ℕ}
variable {l h ε : ℝ}

structure Patch where
  up : Bool
  u : ℕ
  w : ℕ
  n : ℕ
  left : ℝ
  right : ℝ

def Patch.center (p : Patch) (a : ℝ) (S : ℕ → ℝ) :=
  log (dominant p.up a S p.u p.w * bottleneck p.up S p.u p.w)/2

def Patch.level (p : Patch) (a : ℝ) (S : ℕ → ℝ) :=
  log (dominant p.up a S p.u p.w)/2

def Patch.region (p : Patch) := Icc p.left p.right

structure Patch.Valid (p : Patch) (a : ℝ) (S : ℕ → ℝ) (N : Option ℕ) (ε : ℝ) : Prop where
  order : Cuts p.u p.w p.n N
  lo : p.left ≤ p.center a S - 1
  hi : p.center a S + 1 ≤ p.right
  small : bound p.up a S p.u p.w p.n p.left (p.right+2) ≤ ε

structure Rest where
  high : Bool
  u : ℕ
  n : ℕ
  left : ℝ
  right : ℝ

structure Rest.Valid (p : Rest) (a : ℝ) (S : ℕ → ℝ) (N : Option ℕ) : Prop where
  pos : 0 < p.u
  order : p.u < p.n
  long : covers p.n N
  small : quiet p.high a S p.u p.n p.left (p.right+1/2) < 1/8

theorem Patch.Valid.matching {p : Patch} (hv : p.Valid a S N ε)
    (ha : 0 < a) (hS : S 0 = 0) (he : ε ≤ 1/2) :
    Matches (tail ha S 0 N) p.up (p.center a S) (p.level a S) p.left (p.right+2) ε :=
  hv.order.matches ha hS p.up hv.small he

theorem Rest.Valid.clean {p : Rest} (hv : p.Valid a S N) (ha : 0 < a) (hS : S 0 = 0)
    {x : ℝ} (hx : x ∈ Icc p.left p.right) : Plateau (tail ha S 0 N) x (1/2) :=
  plateau p.high ha hS hv.pos hv.order hv.long (by norm_num) hx.1
    (add_le_add hx.2 le_rfl) (by norm_num;exact hv.small)

theorem classify {ι κ : Type*} [Finite ι] [Finite κ]
    (ha : 0 < a) (hS : S 0 = 0) (hn : covers 1 N)
    (p : ι → Patch) (q : κ → Rest)
    (he : 0 < ε) (he' : ε ≤ 1) (he'' : ε^4 ≤ 1/2) (ht : tolerance ε ≤ 1/16)
    (hp : ∀ i, (p i).Valid a S N (ε^4))
    (hq : ∀ k, (q k).Valid a S N)
    (hi : ∀ i, (p i).region ⊆ Icc l h)
    (hd : ∀ i j, i ≠ j → Disjoint (p i).region (p j).region)
    (hc : ∀ x ∈ Icc l h, (∀ i, x ∉ (p i).region) →
      ∃ k, x ∈ Icc (q k).left (q k).right) :
    ∃ r : ι → ℝ, Function.Injective r ∧
      {x ∈ Icc l h | slope (tail ha S 0 N) x = 1/2} = Set.range r ∧
      {x ∈ Icc l h | slope (tail ha S 0 N) x = 1/2}.ncard = Nat.card ι ∧
      ∀ i, r i ∈ (p i).region ∧ |r i - (p i).center a S| ≤ 4*tolerance ε ∧
        1/8 ≤ (if (p i).up then deriv (slope (tail ha S 0 N)) (r i)
          else -deriv (slope (tail ha S 0 N)) (r i)) ∧
        ∀ k : ℝ, 0 < k → r i + log k ∈ Icc (p i).left ((p i).right+2) →
          |log (tail ha S 0 N (exp (-2*(r i + log k))) / tail ha S 0 N (exp (-2*r i)))
            - log (gain (p i).up k)| ≤ 4*(ε^4+4*tolerance ε) := by
  obtain ⟨hs,hk⟩ := regular ha S hn
  have hm (i : ι) := (hp i).matching ha hS he''
  have hy (x : ℝ) (hx : x ∈ Icc l h) (hr : ∀ i, x ∉ (p i).region) :
      Plateau (tail ha S 0 N) x (1/2) := by
    obtain ⟨k,hy⟩ := hc x hx hr
    exact (hq k).clean ha hS hy
  obtain ⟨r,hr,hrange,hnum,hf⟩ := marked_roots (fun i => (p i).up)
    (fun i => (p i).left) (fun i => (p i).right)
    (fun i => (p i).center a S) (fun i => (p i).level a S)
    hk hs he he' ht hi (fun i => (hp i).lo) (fun i => (hp i).hi) hd hm hy
  refine ⟨r,hr,hrange,hnum,?_⟩
  intro i
  obtain ⟨hr',hl,hv⟩ := hf i
  refine ⟨hr',hl,hv,?_⟩
  intro k hpos ht'
  exact ((hm i).gain_error hs hpos ⟨hr'.1,by linarith [hr'.2]⟩ ht').trans
    (by linarith)

assert_kernel_only classify
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
