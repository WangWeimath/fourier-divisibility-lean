module

public import PaperLean.FiveCopies
public import PaperLean.CosetHeights

/-!
# The full exceptional coset operator

The concrete unsigned action uses level representatives at precision
four. The sign and degree factors are inserted only in the proof.
There is no hypothesis on the rows beyond the certified window.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Finset Matrix Truncation LocalMatrix
local notation "S" => ZMod 625
local notation "O" => ℤ_[5]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)

variable {a t r n m κ L : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

set_option synthInstance.maxSize 1024

def copyPoint : Partition r n m → Fin r × Point
  | .inl i => (i.1,i.2.2)
  | .inr i => (i.1,i.2.2)

def coords (i : Partition r n m) : Symmetry.Index 5 := (degree r n m i, (copyPoint i).2)

def onCopies (r n m : ℕ) (f : Symmetry.Index 5 → Symmetry.Index 5 → O) :
    Matrix (Partition r n m) (Partition r n m) O :=
  Matrix.of fun i j => if (copyPoint i).1 = (copyPoint j).1 then f (coords i) (coords j) else 0

variable {g ginv : Point → Mat2 5}

theorem copy_action (hg : RepresentativesAt 4 lift g ginv) (r n m κ : ℕ) :
    signs 5 κ (degree r n m) * onCopies r n m (valueEntry κ g ginv) =
      diagonal (fun i => (5 : O)^degree r n m i) * onCopies r n m (signedEntry κ g ginv) := by
  apply Matrix.ext
  intro i j
  rw [signs, diagonal_mul, diagonal_mul, onCopies, onCopies, of_apply, of_apply]
  split
  · simpa only [coords, Nat.cast_ofNat] using hg.value κ (coords i) (coords j)
  · simp

theorem copy_crosses (ht : t=1 ∨ t=2) (hw : 5^(a+7) ∣ κ+t)
    {B : Matrix (Partition r N m) (Partition r N m) O}
    (act : PolynomialAction B (degree r N m) κ) : Integral.Crosses indexDegree B where
  low j i := crossing act hw (by omega) (.inr j) (.inl i) (Nat.le_add_right _ _) i.2.1.isLt
  cut j l hj hl := by
    have hh : degree r N m (.inr l) < degree r N m (.inr j) := by
      change N + indexDegree l < N + indexDegree j
      omega
    change (5 : O) ∣ B (.inr j) (.inr l)
    simpa only [Nat.cast_ofNat] using act.triangular _ _ hh

/-- Derive the certificate for the required window directly from the
positive-weight entries. -/
def signedWindow (ht : t=1 ∨ t=2) (ha : 4 ≤ a) (hm : 5 ≤ m)
    (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (hn : N ≤ κ) :
    Window hm (onCopies r N m (signedEntry κ g ginv)) := by
  have hn' : N ≤ 250*q+1 := by unfold length; omega
  unfold Window terminalBlock
  apply copies r (certificate ht ha)
  all_goals
    apply Matrix.ext
    rintro ⟨u,i⟩ ⟨v,j⟩
    by_cases he : u = v
    · subst v
      rw [blockDiagonal'_apply_eq]
      simp only [onCopies, Matrix.map_apply, Matrix.submatrix_apply, toBlocks₁₁,
        toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.of_apply, copyPoint, ite_true,
        coords, degree, Integral.degreeAt, indexDegree, Sum.elim_inl, Sum.elim_inr,
        omittedIndex, extraIndex, id_eq, Fin.val_castLE, Nat.add_zero, blocks]
      apply signed_mod hg hw hk <;> omega
    · rw [blockDiagonal'_apply_ne _ _ _ he]
      simp [onCopies, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
        copyPoint, omittedIndex, extraIndex, he]

theorem at_least_five (ht : t=1 ∨ t=2) (hw : 5^(a+7) ∣ κ+t) :
    N+4 ≤ κ := by
  have h₁ := Nat.le_of_dvd (show 0 < κ+t by omega) hw
  rw [pow_add, show 5^7 = (78125 : ℕ) by decide] at h₁
  have h₂ := q_pos a
  unfold length
  omega

/-- The linear loss estimate for the unsigned action on any number of copies. -/
theorem values_exceptional (ht : t=1 ∨ t=2) (ha : 4 ≤ a) (hm : 5 ≤ m)
    (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2)
    {B U : Matrix (Partition r N m) (Partition r N m) O}
    (act : PolynomialAction B (degree r N m) κ) (unit : IsUnit B.det)
    (hu : B * U = onCopies r N m (valueEntry κ g ginv)) :
    let A := (onCopies r N m (signedEntry κ g ginv)).toBlocks₁₁
    Height U (N+1) ((↑(6*r * ∑ j ∈ range N, (N+1-j)) : ℤ) - A.det.valuation) ∧
      A.det.valuation ≤ 2*(6*r)*N := by
  have hn := at_least_five ht hw
  refine height_of_window hm (signedWindow ht ha hm hg hw hk (by omega))
    (signs_unit unit _ κ) (copy_crosses ht hw (signs_action act)) ?_
  rw [Matrix.mul_assoc, hu, copy_action hg]

def reps (L : ℕ) (b : Point) : Mat2 5 :=
  (integralFamily L 4 lift b).map (Int.castRingHom O)

def invReps (L : ℕ) (b : Point) : Mat2 5 :=
  (integralInverse L 4 lift b).map (Int.castRingHom O)

theorem reps_at (hpL : Nat.Coprime L 5) : RepresentativesAt 4 lift (reps L) (invReps L) := by
  exact integralFamily_at 4 lift (by simp [lift, rep]) hpL

abbrev Full (r n κ : ℕ) := Partition r n (κ+1-n)

def coset (L r n κ : ℕ) (B : Matrix (Full r n κ) (Full r n κ) O) :=
  B⁻¹ * onCopies r n (κ+1-n) (valueEntry κ (reps L) (invReps L))

/-- The explicit exceptional estimate at level L and full polynomial weight. -/
theorem coset_exceptional (ht : t=1 ∨ t=2) (ha : 4 ≤ a) (hpL : Nat.Coprime L 5)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2)
    {B : Matrix (Full r N κ) (Full r N κ) O}
    (act : PolynomialAction B (degree r N (κ+1-N)) κ) (unit : IsUnit B.det) :
    ∃ loss : ℕ, loss ≤ 2*(6*r)*N ∧
      Height (coset L r N κ B) (N+1)
        ((↑(6*r * ∑ j ∈ range N, (N+1-j)) : ℤ) - loss) := by
  have hn := at_least_five ht hw
  have hu : B * coset L r N κ B =
      onCopies r N (κ+1-N) (valueEntry κ (reps L) (invReps L)) :=
    B.mul_nonsing_inv_cancel_left _ unit
  have he := values_exceptional ht ha (m := κ+1-N) (by omega) (reps_at hpL)
    hw hk act unit hu
  exact ⟨_,he.2,he.1⟩

end PaperLean.Five.System
