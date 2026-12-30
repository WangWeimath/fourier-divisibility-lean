/-!
# Finite computation in Appendix B.3 (equation "small")

Run with `lake exe checkFive`. This is a standalone, deterministic numerical
check, independent of the proof modules.  It uses no floating point arithmetic.
Rows and columns are degree-major with point order 0,1,2,3,4,∞.

The first N = 6n rows are [A₀ | 125 C | 25 H₀].
The 30 test rows are [R | 125 E | 0].
They are reduced together over Z/625. All scalars lie in [0,625), and
even the unreduced dot products are at most 1500 * 624^2 < 2^32.
-/

namespace CheckFive

abbrev Row := Array UInt32
abbrev Mat := Array Row

def powers (x : UInt32) : Row := Id.run do
  let mut v := #[1]
  for i in [:512] do
    v := v.push (v[i]! * x % 625)
  return v

def inverse (x : UInt32) : UInt32 := Id.run do
  for y in [1:625] do
    if (x * y.toUInt32) % 625 == 1 then return y.toUInt32
  return 0

def pascal : Mat := Id.run do
  let mut m := #[#[1]]
  for i in [1:512] do
    let prev := m[i-1]!
    let mut row := #[1]
    for j in [1:i] do
      row := row.push ((prev[j-1]! + prev[j]!) % 625)
    m := m.push (row.push 1)
  return m

def teich : Row := (Array.range 5).map fun b => (powers b.toUInt32)[125]!

def pointPowers : Mat := teich.map powers

def diffPowers : Mat := (Array.range 25).map fun k =>
  powers (inverse ((teich[k / 5]! + 625 - teich[k % 5]!) % 625))

@[inline] def signed (minus : Bool) (x : UInt32) : UInt32 :=
  if minus && x != 0 then 625 - x else x

/-- Coefficients of the three nonzero cases of equation local, with
the quadratic factors of Appendix B.1. Here χ(-1) = +1. -/
def entry (t c i b j : Nat) : UInt32 := Id.run do
  if b == c then return 0
  if b == 5 then
    if i > j then return 0
    return signed (i % 2 == 1) (pascal[j]![i]! * pointPowers[c]![j-i]! % 625)
  if c == 5 then
    if i < j then return 0
    return signed ((t+j) % 2 == 1) (pascal[t+i-1]![i-j]! * pointPowers[b]![i-j]! % 625)
  let a := (b + 5 - c) % 5
  let nonsquare := a == 2 || a == 3
  let w := pascal[t+j+i-1]![i]! * diffPowers[5*b+c]![t+j+i]! % 625
  return signed ((i % 2 == 1) != nonsquare) w

def system (t n : Nat) : Mat := Id.run do
  let mut m : Mat := #[]
  for i in [:n+5] do
    for c in [:6] do
      let mut row : Row := Array.emptyWithCapacity (6*n+18)
      for j in [:n+1] do
        for b in [:6] do
          let x := entry t c i b j
          row := row.push (if j == n then x * 125 % 625 else x)
      for k in [:12] do
        row := row.push (if 6*i+c+12 == 6*n+k then 25 else 0)
      m := m.push row
  return m

/-- At stage v, all entries of the remaining square are divisible by v.
Look for an entry divisible by v but not 5v. -/
def pivot (m : Mat) (k size : Nat) (v : UInt32) : Option (Nat × Nat) := Id.run do
  for i in [k:size] do
    let row := m[i]!
    for j in [k:size] do
      if row[j]! % (5*v) != 0 then return some (i,j)
  return none

@[inline] def subMul (x y q : UInt32) : UInt32 := (x + (625-y)*q) % 625

/-- Leave the multiplier in column k for back substitution. -/
def eliminate (row top : Row) (k : Nat) (q : UInt32) : Row := Id.run do
  let mut r := row.set! k q
  if q != 0 then
    for j in [k+1:r.size] do
      r := r.set! j (subMul r[j]! top[j]! q)
  return r

def scale (row : Row) (k : Nat) (a : UInt32) : Row := Id.run do
  let mut r := row
  for j in [k:r.size] do
    r := r.set! j (r[j]! * a % 625)
  return r

/-- Recover one row of Y₀ in the original order using the stored multipliers. -/
def recover (m : Mat) (order : Array Nat) (scales : Row) (target : Nat) : Row := Id.run do
  let size := order.size
  let mut weights := m[target]!
  let mut y : Row := Array.replicate size 0
  for l in [:size] do
    let k := size-1-l
    let a := weights[k]! * scales[k]! % 625
    y := y.set! order[k]! a
    let row := m[k]!
    for j in [:k] do
      weights := weights.set! j (subMul weights[j]! row[j]! a)
  return y

/-- Multiply back against *unmodified* rows, independently of the pivot order. -/
def multiplyBack (orig : Mat) (y : Row) : Row := Id.run do
  let mut out : Row := Array.replicate (y.size+18) 0
  for i in [:y.size] do
    let row := orig[i]!
    let a := y[i]!
    if a != 0 then
      for j in [:out.size] do
        out := out.set! j (out[j]! + a * row[j]!)
  return out.map (· % 625)

/-- Add a multiple of a row, reducing only after the whole dot product.
The number of summands in this file is at most 1500. -/
def addMultiple (dst src : Row) (c : UInt32) : Row := Id.run do
  let mut d := dst
  if c != 0 then
    for i in [:d.size] do
      d := d.set! i (d[i]! + c * src[i]!)
  return d

/-- Solve A₀ B = 25 I for every column. First replay the row operations
on 25 I. In backward substitution the rows of the triangular system and
the transformed right side are both divisible by the diagonal entry. -/
def columnCertificate (m : Mat) (order columns : Array Nat) (scales : Row) : IO Mat := do
  let size := order.size
  let mut rhs : Mat := #[]
  for i in [:size] do
    let mut row := (Array.replicate size (0 : UInt32)).set! order[i]! 25
    let factors := m[i]!
    for j in [:i] do
      let c := factors[j]!
      if c != 0 then
        row := addMultiple row rhs[j]! (625 - c)
    let a := scales[i]!
    rhs := rhs.push (row.map (fun x => (x % 625) * a % 625))
  let mut sol : Mat := Array.replicate size #[]
  for l in [:size] do
    let i := size-1-l
    let upper := m[i]!
    let v := upper[i]!
    unless rhs[i]!.all (fun x => x % v == 0) do
      throw (IO.userError s!"bad transformed right side in row {i}")
    let mut row := rhs[i]!.map (· / v)
    for j in [i+1:size] do
      let c := upper[j]! / v
      if c != 0 then
        row := addMultiple row sol[columns[j]!]! (625 - c)
    sol := sol.set! columns[i]! (row.map (· % 625))
  return sol

/-- Verify every entry of A₀ B = 25 I against the original matrix. -/
def checkColumns (orig sol : Mat) : IO Unit := do
  let size := sol.size
  for i in [:size] do
    let input := orig[i]!
    let mut row : Row := Array.replicate size 0
    for j in [:size] do
      row := addMultiple row sol[j]! input[j]!
    for j in [:size] do
      if row[j]! % 625 != (if i == j then 25 else 0) then
        throw (IO.userError s!"column certificate failed at ({i},{j})")

/-- Two base-32 digits per residue, most significant digit first. -/
def encode (row : Row) : String := Id.run do
  let mut line := ""
  for x in row do
    for d in [x.toNat / 32, x.toNat % 32] do
      line := line.push (Char.ofNat (if d < 10 then d+48 else d+87))
  return line

/-- Regenerate the literal tables in the local build directory. The
library checks their contents with ordinary kernel reduction. -/
def emitWitness (t : Nat) (b y : Mat) : IO Unit := do
  let name := if t == 1 then "One" else "Two"
  IO.FS.createDirAll ".lake/generated"
  IO.FS.withFile s!".lake/generated/Witness{name}.lean" .write fun h => do
    h.putStrLn "module\n\npublic import PaperLean.PackedData"
    h.putStrLn "\n/-! Generated by `lake exe checkFive --emit`. Each line is one packed row."
    h.putStrLn "The two tables contain B and the transpose of Y, respectively. -/\n"
    h.putStrLn "@[expose] public section\nnamespace PaperLean.Five.System\n"
    h.putStrLn s!"def inverse{name} : Packed.Table := packed_rows% r#\""
    for row in b do
      h.putStrLn (encode row)
    h.putStrLn "\"#\n"
    h.putStrLn s!"def omitted{name} : Packed.Table := packed_rows% r#\""
    for i in [:b.size] do
      h.putStrLn (encode (y.map (fun row => row[i]!)))
    h.putStrLn "\"#\n\nend PaperLean.Five.System"

def verify (t : Nat) (emit : Bool := false) : IO Unit := do
  unless t == 1 || t == 2 do throw (IO.userError "expected t = 1 or 2")
  let n := 251-t
  let size := 6*n
  let start ← IO.monoMsNow
  let orig := system t n
  let mut m := orig
  let mut order := Array.range size
  let mut columns := Array.range size
  let mut scales : Row := #[]
  let mut v : UInt32 := 1
  let mut counts := #[0, 0, 0]
  let mut e := 0
  for k in [:size] do
    let mut pos := pivot m k size v
    while pos.isNone && v < 25 do
      v := v * 5
      e := e + 1
      pos := pivot m k size v
    let some (i,j) := pos | throw (IO.userError s!"t={t}: no pivot dividing 25 at {k}")
    counts := counts.set! e (counts[e]! + 1)
    m := m.swapIfInBounds k i
    order := order.swapIfInBounds k i
    -- Column swaps include earlier rows of the upper triangle.
    if j != k then
      columns := columns.swapIfInBounds k j
      for l in [:m.size] do
        m := m.modify l (fun r => r.swapIfInBounds k j)
    let x := m[k]![k]!
    let a := inverse (x / v)
    unless a * x % 625 == v do throw (IO.userError s!"bad normalization at {k}")
    scales := scales.push a
    m := m.modify k (fun row => scale row k a)
    let top := m[k]!
    for l in [k:size] do
      unless top[l]! % v == 0 do throw (IO.userError s!"bad pivot row at {k}")
    for l in [k+1:m.size] do
      let z := m[l]![k]!
      unless z % v == 0 do throw (IO.userError s!"incompatible entry at ({l},{k})")
      if z != 0 then
        m := m.modify l (fun row => eliminate row top k (z/v))
  let mut yRows : Mat := #[]
  for l in [size:size+30] do
    for j in [size:size+18] do
      unless m[l]![j]! == 0 do throw (IO.userError s!"nonzero residual at ({l},{j})")
    let y := recover m order scales l
    yRows := yRows.push y
    let product := multiplyBack orig y
    unless product == orig[l]! do throw (IO.userError s!"row {l} failed direct substitution")
  let sol ← columnCertificate m order columns scales
  checkColumns orig sol
  if emit then emitWitness t sol yRows
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"PASS t={t} n={n} size={size} pivots(1,5,25)={counts} rowEntries={30*(size+18)} columnEntries={size*size} time={elapsed} ms"

end CheckFive

def main (args : List String) : IO Unit := do
  let emit := args.contains "--emit"
  IO.println s!"Teichmueller representatives modulo 625: {CheckFive.teich}"
  CheckFive.verify 1 emit
  CheckFive.verify 2 emit
