module

public import PaperLean.WeightAction
public import PaperLean.RadiusIntertwine

/-!
# The change of weight at a fixed radius

For a fixed finite family of slash actions we exhibit a truncation
and a weight modulus sufficient for the height comparison. Both
depend only on the radius, the differentiation order, the prime and
the number of copies. They apply to both weight branches.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h m : ℕ}
local notation "π" => (PadicInt.toZModPow (p := p) m)

/-- Each entry is a finite sum independent of the varying weight. -/
structure Family (p : ℕ) [Fact p.Prime] (I : Type*) where
  entry : I → I → Entries p
  fixed : ∀ i j, Fixed (entry i j)

namespace Family
variable {I : Type*} {l : ℕ}

def window (F : Family p I) (κ n : ℕ) : Matrix (Rect I n) (Rect I n) O :=
  Matrix.of fun i j => F.entry i.1 j.1 κ i.2.val j.2.val

/-- Low columns come first. The remaining columns have degree i+h. -/
def split (I : Type*) (h l : ℕ) :
    (Rect I h ⊕ Rect I l) ≃ Rect I (l+h) where
  toFun
    | .inl i => (i.1,⟨i.2.val,by omega⟩)
    | .inr i => (i.1,⟨i.2.val+h,by omega⟩)
  invFun x := if e : x.2.val < h then .inl (x.1,⟨x.2.val,e⟩)
    else .inr (x.1,⟨x.2.val-h,by omega⟩)
  left_inv x := by
    rcases x with ⟨i,j⟩|⟨i,j⟩ <;> simp
  right_inv x := by
    rcases x with ⟨i,j⟩
    by_cases he : j.val < h <;> simp [he, Fin.ext_iff]
    omega

def partition (F : Family p I) (κ h l : ℕ) :=
  (F.window κ (l+h)).submatrix (split I h l) (split I h l)

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem window_rows (F : Family p I) (κ n : ℕ) : RowsAt (F.window κ n) deg :=
  fun i j => (F.fixed i.1 j.1).degree_dvd κ i.2.val j.2.val

theorem partition_height (F : Family p I) (κ h l s : ℕ) (x : ℤ) :
    Height (F.partition κ h l) s x ↔ Height (F.window κ (l+h)) s x := by
  change Height (reindex (split I h l).symm (split I h l).symm (F.window κ (l+h))) _ _ ↔ _
  unfold Height
  simp only [← reverse_charpoly, charpoly_reindex]

def derivative (p : ℕ) [Fact p.Prime] (I : Type*) [DecidableEq I] (h l : ℕ) :
    Matrix (Rect I l) (Rect I l) ℤ_[p] :=
  diagonal fun i => ((i.2.val+h).choose h : ℤ_[p])

theorem derivative_ne (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] [DecidableEq I] (h l : ℕ) :
    (derivative p I h l).det ≠ 0 := by
  rw [derivative,det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro i _
  exact_mod_cast (Nat.choose_pos (Nat.le_add_left h i.2.val)).ne'

theorem low_columns (F : Family p I) (hw : p^(m+margin p h) ∣ κ+1-h)
    (hl : l+2*h ≤ κ+1) :
    (derivative p I h l * (F.partition κ h l).toBlocks₂₁).map π = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, derivative, diagonal_mul]
  have he := (F.fixed i.1 j.1).bol hw i.2.val j.2.val (by omega)
  rw [Nat.choose_eq_zero_of_lt j.2.isLt, Nat.cast_zero, zero_mul, zero_mul, map_zero] at he
  exact he

theorem high_columns (F : Family p I) (hw : p^(m+margin p h) ∣ κ+1-h)
    (hl : l+2*h ≤ κ+1) :
    (derivative p I h l * (F.partition κ h l).toBlocks₂₂).map π =
      (((p : O)^h • F.window (κ-2*h) l) * derivative p I h l).map π := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.map_apply, derivative, diagonal_mul,
    mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (_ * _), ← mul_assoc]
  have he := (F.fixed i.1 j.1).bol hw i.2.val (j.2.val+h) (by omega)
  rw [Nat.add_sub_cancel] at he
  exact he

def exponent (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] [DecidableEq I] (h l s : ℕ) :=
  threshold (Rect I h) (derivative p I h l) (s+h) + margin p h

theorem finite_shift (F : Family p I) (hw : p^exponent p I h l s ∣ κ+1-h)
    (hl : l+2*h ≤ κ+1) {x y : ℤ} (hx : Height (F.window κ h) (s+h) x)
    (hy : Height (F.window (κ-2*h) l) s y) :
    Height (F.window κ (l+h)) (s+h) (x+y) := by
  rw [← partition_height]
  exact block_height (derivative_ne p I h l) hx (Radius.shift hy h)
    (F.low_columns hw hl) (F.high_columns hw hl)

def depth (d h s : ℕ) := precision d (s+h) + precision d s

/-- An explicit form of the shifted height estimate, valid for every
weight satisfying the two inequalities and one divisibility. -/
theorem weight_shift (F : Family p I)
    (hw : p^exponent p I h (depth (Fintype.card I) h s) s ∣ κ+1-h)
    (hn : depth (Fintype.card I) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ) {y : ℤ}
    (hy : Height (F.window (κ-2*h) (κ-2*h+1)) s y) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ (Fintype.card I : ℤ)*h*(s+h : ℕ) ∧
      Height (F.window κ (κ+1)) (s+h) (x+y) := by
  let l := depth (Fintype.card I) h s
  obtain ⟨x,hx⟩ := height_exists (F.window κ h) (s+h)
  refine ⟨x,Radius.nonneg hx,?_,?_⟩
  · simpa [Rect] using dim_upper hx
  have hj : l ≤ κ-2*h+1 := by dsimp [l]; omega
  have hi : l+h ≤ κ+1 := by dsimp [l]; omega
  have hs : precision (Fintype.card I) s ≤ l := Nat.le_add_left _ _
  have ht : precision (Fintype.card I) (s+h) ≤ l+h := le_trans
    (show precision (Fintype.card I) (s+h) ≤ l from Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hu : Height (F.window (κ-2*h) l) s y := (cut_height (F.window_rows _ _) hj hs).mp hy
  apply (cut_height (F.window_rows _ _) hi ht).mpr
  exact F.finite_shift hw hn hx hu

end Family

end PaperLean.Symbols
