import Init

namespace AlkeneOrientedLink

/-- The signed Gauss linking number is given for two chosen ring
orientations. 'same' compares their departing carriers at the C=C. -/
structure Frame where
  lk : Int
  same : Bool
deriving DecidableEq

def signed (f : Frame) : Int := if f.same then f.lk else -f.lk

def reverseOne (f : Frame) : Frame := ⟨-f.lk, !f.same⟩
def reflect (f : Frame) : Frame := ⟨-f.lk, f.same⟩
def switchAlkene (f : Frame) : Frame := ⟨f.lk, !f.same⟩

theorem direction_independent (f : Frame) : signed (reverseOne f) = signed f := by
  obtain ⟨l, s⟩ := f; cases s <;> simp [signed, reverseOne]

/-- Complete for the pair of input measurements modulo carrier choice,
not for ambient isotopy classes of spatial graphs. -/
theorem orbit_iff (a b : Frame) :
    signed a = signed b ↔ b = a ∨ b = reverseOne a := by
  obtain ⟨l,s⟩ := a; obtain ⟨k,t⟩ := b
  cases s <;> cases t <;> simp [signed, reverseOne] <;> omega

theorem mirror_negates (f : Frame) : signed (reflect f) = -signed f := by
  obtain ⟨l,s⟩ := f; cases s <;> simp [reflect, signed]

theorem switch_negates (f : Frame) : signed (switchAlkene f) = -signed f := by
  obtain ⟨l,s⟩ := f; cases s <;> simp [switchAlkene, signed]

theorem mirror_distinguished_iff (f : Frame) :
    signed (reflect f) ≠ signed f ↔ f.lk ≠ 0 := by
  obtain ⟨l,s⟩ := f; cases s <;> simp [reflect, signed] <;> omega

/-- Measuring only whether each ring label selects the original carrier
is enough to compare the oriented linking number with isotope E/Z. -/
def isotopeFrame (f : Frame) (a b : Bool) : Frame :=
  if xor a b then reverseOne f else f

theorem isotope_readout (f : Frame) (a b : Bool) :
    signed (isotopeFrame f a b) = signed f := by
  cases a <;> cases b <;> simp [isotopeFrame, direction_independent]

/-- Exact arithmetic replay on the deposited SDF grid (10⁻⁴ Å). This
reader uses the documented carbon order of these fixtures. The Python
replay checks the graph and rediscovers the rings without that order. -/
private structure P where
  x : Int
  y : Int
  z : Int

private def minus (a b : P) : P := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
private def det (a b : P) := a.x*b.y-a.y*b.x
private def dot (a b : P) := a.x*b.x+a.y*b.y+a.z*b.z

private def crossing (a b c d : P) : Option Int := do
  let u := minus b a; let v := minus d c; let w := minus c a
  let den := det u v
  if den == 0 then return ← none
  let sgn : Int := if den > 0 then 1 else -1
  let h := den*sgn
  let t := det w v * sgn; let s := det w u * sgn
  if t < 0 || t > h || s < 0 || s > h then return 0
  if t == 0 || t == h || s == 0 || s == h then return ← none
  let z := (a.z-c.z)*h+t*u.z-s*v.z
  if z == 0 then return ← none
  return if z > 0 then sgn else -sgn

private def decimal (s : String) : Option Int := do
  let [a,b] := s.splitOn "." | none
  if b.length != 4 then return ← none
  (a++b).toInt?

private def point (line : String) : Option P := do
  let x :: y :: z :: "C" :: _ := (line.splitOn " ").filter (· != "") | none
  return ⟨← decimal x, ← decimal y, ← decimal z⟩

private def readExample (sdf : String) (n : Nat) : Option Int := do
  let atoms ← (((sdf.splitOn "\n").drop 4).take (2*n)).mapM point
  let left := atoms.take n
  let rs := atoms.drop n
  -- In the deposited drawings the second terminus is halfway around its ring.
  let right := rs.drop (n/2) ++ rs.take (n/2)
  let p ← left.head?; let q ← right.head?
  let axis := minus q p
  let proj := fun a b =>
    let u := minus a p; let v := minus b q
    dot u v * dot axis axis - dot u axis * dot v axis
  let a ← left[1]?; let b ← left.getLast?; let c ← right[1]?; let d ← right.getLast?
  let vals := [proj a c, proj a d, proj b c, proj b d]
  let same := proj a c > 0
  if vals.contains 0 || vals.map (fun v => decide (v > 0)) != [decide same, !decide same, !decide same, decide same] then return ← none
  let mut sum : Int := 0
  for (a,b) in left.zip (left.drop 1 ++ [p]) do
    for (c,d) in right.zip (right.drop 1 ++ [q]) do
      sum := sum + (← crossing a b c d)
  if sum % 2 != 0 then return ← none
  return signed ⟨sum/2, decide same⟩

#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/linked-12.sdf") 12 == some 1
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/free-12.sdf") 12 == some 0
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/linked-16.sdf") 16 == some (-1)
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/free-16.sdf") 16 == some 0
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/linked-20.sdf") 20 == some (-1)
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/free-20.sdf") 20 == some 0
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/linked-24.sdf") 24 == some (-1)
#guard readExample (include_str "../../docs/papers/data/alkene-linked-rings/free-24.sdf") 24 == some 0

end AlkeneOrientedLink
