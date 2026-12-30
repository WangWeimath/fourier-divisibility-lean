module

public import PaperLean.PackedArithmetic
public import Mathlib.Data.Matrix.Mul

/-!
# Checking rectangular products over a residue ring

This interface packages the single-row proof for arbitrary finite
matrices. The full test verifies the digit widths and all row checks
in one Boolean. Large certificates can split the same checks into
intervals and use the row interface directly.
-/

@[expose] public section
namespace PaperLean.Packed

variable {r k n m : ℕ} [NeZero m]

/-- Zero extension makes the packed functions independent of proofs
of the index bounds. -/
def entry (A : Matrix (Fin r) (Fin k) (ZMod m)) (i j : ℕ) : ℕ :=
  if hi : i < r then if hj : j < k then (A ⟨i,hi⟩ ⟨j,hj⟩).val else 0 else 0

def packedRow (A : Matrix (Fin r) (Fin k) (ZMod m)) (i : ℕ) := pack k (entry A i)

theorem entry_lt (A : Matrix (Fin r) (Fin k) (ZMod m)) (i j : ℕ) : entry A i j < m := by
  have hm := NeZero.pos m
  unfold entry
  split
  · split
    · exact ZMod.val_lt _
    · exact hm
  · exact hm

theorem entry_fin (A : Matrix (Fin r) (Fin k) (ZMod m)) (i : Fin r) (j : Fin k) :
    (entry A i.val j.val : ZMod m) = A i j := by
  simp [entry, i.isLt, j.isLt]

theorem packed_digit (A : Matrix (Fin r) (Fin k) (ZMod m)) (i : ℕ) (j : Fin k)
    (hm : m ≤ 1024) : digit (packedRow A i) j.val = entry A i j.val :=
  digit_pack _ (fun l _ => (entry_lt A i l).trans_le (hm.trans (by decide))) j.isLt

variable (A : Matrix (Fin r) (Fin k) (ZMod m))
variable (B : Matrix (Fin k) (Fin n) (ZMod m))
variable (D : Matrix (Fin r) (Fin n) (ZMod m))

def checkProductRow (w : ℕ) (i : ℕ) :=
  compareRows m w n (dot k (entry A i) (packedRow B)) (packedRow D i)

/-- A sufficient bound for the accumulator and the comparison mask. -/
def fits (m k b w : ℕ) : Bool :=
  decide (m ≤ 1024 ∧ b ≤ 32 ∧ w ≤ 32 ∧ 1024+m*2^w ≤ radix ∧ k*(m*2^b) < radix)

theorem matrix_of_rows {b w : ℕ} (hs : fits m k b w = true)
    (hb : Holds (fun i => small n b (packedRow B i)) 0 k)
    (hc : Holds (checkProductRow A B D w) 0 r) : A*B = D := by
  have ⟨hm,hb',hw,hq,ha⟩ := of_decide_eq_true hs
  apply Matrix.ext
  intro i j
  have hd (l : ℕ) (hl : l < n) : digit (packedRow D i.val) l < 1024 := by
    rw [packed_digit D i.val (⟨l,hl⟩ : Fin n) hm]
    exact (entry_lt D _ _).trans_le hm
  have he := row_product (f := entry A i.val) (g := packedRow B)
    hq hw ha (fun a _ => (entry_lt A i.val a).le)
    (fun a h => hb a (Nat.zero_le _) (by omega)) hb' hd
    (hc i.val (Nat.zero_le _) (by omega)) j.isLt
  rw [packed_digit D _ j hm,entry_fin] at he
  rw [Matrix.mul_apply,← he]
  apply Finset.sum_congr rfl
  intro l _
  rw [entry_fin,packed_digit B _ j hm,entry_fin]

/-- A single executable test. The two widths b and w bound the
digits of B and the quotient in the congruence check. -/
def checkProduct (b w : ℕ) : Bool :=
  fits m k b w && checkRange (fun i => small n b (packedRow B i)) 0 k &&
    checkRange (checkProductRow A B D w) 0 r

theorem checkProduct_sound {b w : ℕ} (h : checkProduct A B D b w = true) : A*B = D := by
  simp only [checkProduct,Bool.and_eq_true] at h
  exact matrix_of_rows A B D h.1.1 (of_check h.1.2) (of_check h.2)

end PaperLean.Packed
