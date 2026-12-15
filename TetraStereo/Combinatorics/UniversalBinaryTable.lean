import TetraStereo.Combinatorics.UniversalBinaryBounds

/-!
# A fixed table for every finite stereochemical request

A key records which measurement is requested, including the order of its
arguments. Bond and nonbond rows both constrain ordinary distance.
Inactive keys impose nothing, even if their arguments repeat.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

variable {I : Type}

def write (k : Constraint I) (b : Band) : Constraint I :=
  match k with
  | .bond i j _ | .nonbond i j _ => .bond i j b
  | .dot i x j _ => .dot i x j b
  | .bend i x j _ => .bend i x j b
  | c => c

def key (c : Constraint I) : Constraint I := write c {}

def band : Constraint I → Band
  | .bond _ _ b | .nonbond _ _ b | .dot _ _ _ b | .bend _ _ _ b => b
  | _ => {}

theorem original (c : Constraint I) (p : I → V) :
    (write (key c) (band c)).Holds p ↔ c.Holds p := by cases c <;> rfl

private theorem lift_all (bs : List Band) (h : bs ≠ []) (P : Prop) :
    (∀ _b ∈ bs, P) ↔ P := by
  cases bs with
  | nil => contradiction
  | cons a as => exact ⟨fun g => g a (by simp),fun p _ _ => p⟩

theorem write_tight (k : Constraint I) (bs : List Band) (p : I → V) (h : bs ≠ []) :
    (write k (tight bs)).Holds p ↔ ∀ b ∈ bs, (write k b).Holds p := by
  cases k <;> simp only [write,Constraint.Holds,Bend,tight_iff,
    forall_and,lift_all bs h]

def table (atoms : List I) : List (Constraint I) :=
  let pairs := atoms.product atoms
  let triples := atoms.product pairs
  let quads := atoms.product triples
  pairs.map (fun x => .bond x.1 x.2 {}) ++
  triples.map (fun x => .dot x.1 x.2.1 x.2.2 {}) ++
  triples.map (fun x => .bend x.1 x.2.1 x.2.2 {}) ++
  quads.map (fun x => .hand x.1 x.2.1 x.2.2.1 x.2.2.2 .positive) ++
  quads.map (fun x => .hand x.1 x.2.1 x.2.2.1 x.2.2.2 .negative) ++
  quads.map (fun x => .alkene x.1 x.2.1 x.2.2.1 x.2.2.2 .E) ++
  quads.map (fun x => .alkene x.1 x.2.1 x.2.2.1 x.2.2.2 .Z) ++
  quads.map (fun x => .disjoint x.1 x.2.1 x.2.2.1 x.2.2.2)

theorem table_length (atoms : List I) :
    (table atoms).length = atoms.length^2 + 2*atoms.length^3 + 5*atoms.length^4 := by
  have lp (xs : List I) {β : Type} (ys : List β) :
      (xs.product ys).length = xs.length * ys.length := List.length_product xs ys
  simp only [table,List.length_append,List.length_map,lp]
  ring

theorem in_table (atoms : List I) (full : ∀ i, i ∈ atoms) (c : Constraint I) :
    key c ∈ table atoms := by
  cases c
  case hand s => cases s <;> simp [key,write,table,List.mem_map,full,Prod.exists]
  case alkene g => cases g <;> simp [key,write,table,List.mem_map,full,Prod.exists]
  all_goals simp [key,write,table,List.mem_map,full,Prod.exists]

variable [DecidableEq I]

def buckets (cs : List (Constraint I)) (k : Constraint I) : List Band :=
  (cs.filter fun c => decide (key c = k)).map band

theorem buckets_mem (cs : List (Constraint I)) (k : Constraint I) (b : Band) :
    b ∈ buckets cs k ↔ ∃ c ∈ cs, key c = k ∧ band c = b := by
  simp [buckets,and_assoc]

theorem buckets_iff (cs : List (Constraint I)) (p : I → V)
    (ks : List (Constraint I)) (cover : ∀ c ∈ cs, key c ∈ ks) :
    (∀ k ∈ ks, buckets cs k ≠ [] → (write k (tight (buckets cs k))).Holds p) ↔
    ∀ c ∈ cs, c.Holds p := by
  constructor
  · intro h c hc
    have mem := (buckets_mem cs (key c) (band c)).mpr ⟨c,hc,rfl,rfl⟩
    have ne := List.ne_nil_of_mem mem
    exact (original c p).mp ((write_tight _ _ _ ne).mp (h _ (cover c hc) ne) _ mem)
  · intro h k _ ne
    apply (write_tight k _ p ne).mpr
    intro b hb
    obtain ⟨c,hc,rfl,rfl⟩ := (buckets_mem _ _ _).mp hb
    exact (original c p).mpr (h c hc)

assert_kernel_only table_length
assert_kernel_only in_table
assert_kernel_only buckets_iff
end TetraStereo.Combinatorics.Universal.Binary
