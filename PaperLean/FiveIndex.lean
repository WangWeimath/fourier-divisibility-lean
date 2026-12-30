module

public import PaperLean.FiveCheck
public import PaperLean.FiveSystems
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact indexing and entries of the certificate matrices

The checker enumerates the six points as 0,1,2,3,4,∞ and uses the
degree as the outer index. We identify its natural number entries
with the reduction of the original five-adic coefficients.
-/

@[expose] public section
namespace PaperLean.Five.System.Check

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "S" => ZMod 625
local notation "K" => ZMod 5
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)

def number : Point → ℕ
  | none => 5
  | some b => b.val

theorem number_lt (b : Point) : number b < 6 := by
  cases b with
  | none => decide
  | some b => exact lt_trans (ZMod.val_lt b) (by decide)

def pointEquiv : Point ≃ Fin 6 where
  toFun b := ⟨number b,number_lt b⟩
  invFun i := if i.val = 5 then none else some (i.val : K)
  left_inv := by intro b; cases b with
               | none => rfl
               | some b =>
                 simp only [number, ite_eq_right (ZMod.val_lt b).ne, ZMod.natCast_zmod_val]
  right_inv := by
    intro i
    apply Fin.ext
    simp only
    split
    · exact (by assumption : i.val = 5).symm
    · rw [number,ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

def index (n : ℕ) : Low n ≃ Fin (6*n) :=
  ((Equiv.prodCongr (Equiv.refl _) pointEquiv).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm n 6))

/-- Degree-major numerical index. -/
def idx (i : ℕ) (c : Point) := number c + 6*i

theorem index_val {n : ℕ} (i : Low n) : (index n i).val = idx i.1.val i.2 := rfl

theorem idx_shift (i n : ℕ) (c : Point) : idx (n+i) c = 6*n + idx i c := by
  unfold idx
  omega

theorem factorial_eq (i : ℕ) : factorial i = Nat.factorial i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.factorial_succ, ← ih]
    rfl

theorem choose_eq {n k : ℕ} (hk : k ≤ n) : choose n k = n.choose k := by
  rw [Nat.choose_eq_factorial_div_factorial hk, choose,
    factorial_eq, factorial_eq, factorial_eq]
  rfl

theorem repr5_eq (b : K) : (repr5 b.val : S) = rep b := by
  change ((b.val^125 % 625 : ℕ) : S) = _
  rw [ZMod.natCast_mod, Nat.cast_pow, rep]

theorem invDiff_eq (b c : K) (h : b ≠ c) :
    (invDiff b.val c.val : S) = (rep b - rep c)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  revert b c
  decide +kernel

theorem sign5_eq (b c : K) : (sign5 b.val c.val : S) = sign (b-c) := by
  revert b c
  decide +kernel

theorem neg_eq (i : ℕ) : (neg i : S) = (-1 : S)^i := by
  simp only [neg, cond_eq_ite, Nat.beq_eq]
  change ((if i%2 = 0 then 1 else 624 : ℕ) : S) = _
  split
  · rename_i hi
    rw [Nat.cast_one, (show Even i from Nat.even_iff.mpr hi).neg_one_pow]
  · rename_i hi
    rw [(show Odd i from Nat.odd_iff.mpr (by omega)).neg_one_pow]
    decide

private theorem pown (a b : ℕ) : Nat.pow a b = a^b := rfl

theorem coefficient_eq {t : ℕ} (ht : 1 ≤ t) (i : ℕ) (c : Point) (j : ℕ) (b : Point) :
    (coefficient t i (number c) j (number b) : S) = residueEntry t i c j b := by
  simp only [coefficient, cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq,
    Nat.sub_eq, pown]
  cases c with
  | none =>
    cases b with
    | none => simp [residueEntry, number]
    | some b =>
      simp only [number, ite_eq_right (ZMod.val_lt b).ne, ite_true, residueEntry]
      split
      · rw [choose_eq (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, neg_eq, repr5_eq]
      · exact Nat.cast_zero
  | some c =>
    cases b with
    | none =>
      simp only [number, ite_eq_right (ZMod.val_lt c).ne', ite_true, residueEntry]
      split
      · rw [choose_eq (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, neg_eq, repr5_eq]
      · rename_i h
        simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]
    | some b =>
      have he : b.val = c.val ↔ b = c := (ZMod.val_injective 5).eq_iff
      rw [ite_eq_right (show number (some b) ≠ 5 from (ZMod.val_lt b).ne),
        ite_eq_right (show number (some c) ≠ 5 from (ZMod.val_lt c).ne)]
      simp only [number, he, residueEntry]
      split
      · exact Nat.cast_zero
      · rename_i h
        rw [choose_eq (by omega)]
        simp only [Nat.cast_mul, Nat.cast_pow, neg_eq, invDiff_eq b c h, sign5_eq, mul_assoc]

theorem mat_lt (t i j : ℕ) : mat t i j < 625 := Nat.mod_lt _ (by decide)

theorem mat_eq {t : ℕ} (ht : 1 ≤ t) (i : ℕ) (c : Point) (j : ℕ) (b : Point) :
    (mat t (idx i c) (idx j b) : S) = φ (entry t i c j b) := by
  change ((coefficient t (idx i c / 6) (idx i c % 6) (idx j b / 6) (idx j b % 6) % 625 : ℕ) : S) = _
  have hd (d : ℕ) (w : Point) : idx d w / 6 = d ∧ idx d w % 6 = number w := by
    have := number_lt w
    unfold idx
    omega
  rw [ZMod.natCast_mod, (hd _ _).1, (hd _ _).2, (hd j b).1, (hd j b).2, entry_mod,
    coefficient_eq ht]

end PaperLean.Five.System.Check
