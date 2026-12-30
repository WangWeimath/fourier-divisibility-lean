module

public import PaperLean.Model
import Mathlib.Tactic.Ring

/-!
# Transposition at the cutoff for t = 1

The indices of the local matrix are pairs of a degree and a point of the
projective line. The formulas below are the entries of equation local at
t = 1, before either Taylor change of coordinates. A twist multiplies the
finite entries by χ(b-c) and the row at infinity by χ(-1).
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symmetry

open Matrix
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev Index (p : ℕ) := ℕ × Option (ZMod p)

/-- The coefficient of degree i in the column at infinity, namely in
(c-z)^j. The binomial coefficient vanishes when j < i. -/
def atInfinity (i j : ℕ) (c : K) : K :=
  (-1 : K)^i * j.choose i * c^(j-i)

/-- The reduced local entry. A positive power of the reciprocal makes
the finite diagonal zero. The choice χ = 1 gives the untwisted entries. -/
def entry (χ : K → K) : Index p → Index p → K
  | (i, some c), (j, some b) =>
    χ (b-c) * (i+j).choose i * ((-1 : K)^i * ((b-c)⁻¹)^(i+j+1))
  | (i, some c), (j, none) => atInfinity i j c
  | (i, none), (j, some b) => -χ (-1) * atInfinity j i b
  | (_, none), (_, none) => 0

@[simp] theorem entry_same_point (χ : K → K) (i j : ℕ) (c : Option K) :
    entry χ (i, c) (j, c) = 0 := by
  cases c <;> simp [entry]

private theorem swap_sign (i j : ℕ) (x : K) :
    (-1 : K)^j * (-x)^(i+j+1) = -((-1 : K)^i * x^(i+j+1)) := by
  rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : K), pow_add (-1 : K)]
  calc
    _ = ((-1 : K)^j * (-1)^j) * (-((-1 : K)^i * x^(i+j+1))) := by ring
    _ = _ := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Transposition contributes one minus sign in addition to χ(-1). -/
theorem entry_swap {χ : K → K} (hχ : ∀ x, χ (-x) = χ (-1) * χ x)
    (hs : χ (-1) * χ (-1) = 1) (x y : Index p) :
    entry χ y x = -χ (-1) * entry χ x y := by
  rcases x with ⟨i, _ | c⟩ <;> rcases y with ⟨j, _ | b⟩
  · simp [entry]
  · rw [entry, entry, ← mul_assoc, neg_mul_neg, hs, one_mul]
  · rfl
  · rw [entry, entry, Nat.add_comm j i, Nat.choose_symm_add (a := i) (b := j),
      show c-b = -(b-c) by abel, hχ, inv_neg, swap_sign]
    ring

/-- Exponent zero removes the twist. Exponent (p-1)/2 gives the reduction
of the quadratic twist, with sign (-1)^((p+1)/2). -/
theorem power_swap (k : ℕ) (x y : Index p) :
    entry (fun z => z^k) y x = (-1 : K)^(k+1) * entry (fun z => z^k) x y := by
  have hχ (z : K) : (-z)^k = (-1 : K)^k * z^k := by
    rw [neg_eq_neg_one_mul z, mul_pow]
  have hs : (-1 : K)^k * (-1)^k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [entry_swap (χ := fun z => z^k) hχ hs x y, pow_succ, mul_neg_one]

theorem untwisted_swap (x y : Index p) : entry (fun _ => 1) y x = -entry (fun _ => 1) x y := by
  simpa using power_swap 0 x y

theorem quadratic_swap (x y : Index p) :
    entry (fun z => z^((p-1)/2)) y x =
      (-1 : K)^((p+1)/2) * entry (fun z => z^((p-1)/2)) x y := by
  have hp := (Fact.out (p := p.Prime)).pos
  rw [power_swap, show (p-1)/2 + 1 = (p+1)/2 by omega]

variable {I J C : Type*} [DecidableEq C]

/-- Restrict a direct sum of identical local matrices to any two lists
of indices. The first component of each index labels the copy. -/
def block (χ : K → K) (rows : I → C × Index p) (cols : J → C × Index p) : Matrix I J K :=
  Matrix.of fun i j =>
    if (rows i).1 = (cols j).1 then entry χ (rows i).2 (cols j).2 else 0

theorem transpose_block (k : ℕ) (rows : I → C × Index p) (cols : J → C × Index p) :
    (block (fun z => z^k) rows cols)ᵀ =
      (-1 : K)^(k+1) • block (fun z => z^k) cols rows := by
  ext i j
  simp only [block, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (rows j).1 = (cols i).1
  · rw [ite_eq_left h, ite_eq_left h.symm, power_swap k (cols i).2 (rows j).2]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

/-- The two block identities used in the first alternative of the cutoff test. -/
theorem cutoff_blocks (k : ℕ) (low : I → C × Index p) (mid : J → C × Index p) :
    let T := fun z : K => z^k
    let ε := (-1 : K)^(k+1)
    (block T low low)ᵀ = ε • block T low low ∧
      block T low mid = ε • (block T mid low)ᵀ := by
  refine ⟨transpose_block k low low, ?_⟩
  simpa using congrArg Matrix.transpose (transpose_block k low mid)

variable {H : Type*} [Fintype I]
local notation "Ω" => ((I ⊕ J) ⊕ H)
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The entry comparison modulo p through the cutoff degree suffices
to supply the symmetry alternative in the determinant argument. -/
theorem cutoffTest (k : ℕ) (idx : I ⊕ J → C × Index p)
    (V : Matrix Ω Ω ℤ_[p]) (e : Ω → ℕ) (n : ℕ)
    (h : (V.submatrix (Sum.inl : I ⊕ J → Ω) Sum.inl).map ρ =
      block (fun z => z^k) idx idx) :
    Truncation.CutoffTest V e n := by
  have ht := transpose_block k idx idx
  rw [← h] at ht
  refine Or.inl ⟨(-1 : K)^(k+1), (-1 : K)^(k+1), ?_, ?_⟩
  · exact Matrix.ext fun i j => congrArg (fun M => M (.inl i) (.inl j)) ht
  · exact Matrix.ext fun i j => congrArg (fun M => M (.inr j) (.inl i)) ht

end PaperLean.Symmetry
