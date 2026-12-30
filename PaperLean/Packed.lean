module

/-!
# Arithmetic for checking many matrix columns at once

One natural number holds a row in base 2^32. The operations below use
only the natural number primitives reduced by the Lean kernel. A mask
bounds the digits of each quotient and thus prevents carries between
adjacent columns. The proofs of correctness are in PackedArithmetic.
-/

@[expose] public section
namespace PaperLean.Packed

def total (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun k v => Nat.add v (f k)) n

/-- A row with the low w bits set in each of the n positions. -/
def mask (n w : Nat) : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 n)) 1) 4294967295)
    (Nat.sub (Nat.shiftLeft 1 w) 1)

def small (n w x : Nat) : Bool := Nat.beq (Nat.land x (mask n w)) x

/-- Verify x = y + m q as a natural number and bound every digit of q. -/
def compareRows (m w n x y : Nat) : Bool :=
  let q := Nat.div (Nat.sub x y) m
  Nat.beq x (Nat.add y (Nat.mul m q)) && small n w q

def dot (n : Nat) (f g : Nat → Nat) : Nat :=
  total n (fun k => Nat.mul (f k) (g k))

def single (i x : Nat) : Nat := Nat.shiftLeft x (Nat.mul 32 i)

def pack (n : Nat) (f : Nat → Nat) : Nat := total n (fun i => single i (f i))

def checkRange (f : Nat → Bool) (k n : Nat) : Bool :=
  Nat.rec true (fun j r => r && f (Nat.add k j)) n

/-- A row predicate holds on the interval [k, k+n). -/
def Holds (f : Nat → Bool) (k n : Nat) : Prop :=
  ∀ i, k ≤ i → i < k+n → f i = true

theorem of_check {f : Nat → Bool} {k n : Nat} (h : checkRange f k n = true) :
    Holds f k n := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    change (checkRange f k n && f (k+n)) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
    intro i hi hj
    by_cases he : i = k+n
    · exact he.symm ▸ h₂
    · exact ih h₁ i hi (by omega)

theorem Holds.join {f : Nat → Bool} {k a b : Nat}
    (h : Holds f k a) (h' : Holds f (k+a) b) : Holds f k (a+b) := by
  intro i hi hj
  by_cases he : i < k+a
  · exact h i hi he
  · exact h' i (by omega) (by omega)

end PaperLean.Packed
