module

public import PaperLean.FiveCompletion

/-!
# Retained and omitted coefficients after reassembly

Reconstructing the retained part uses the correction from the
short component. Reading the five omitted degrees requires only
the component tails, since the retained polynomial has degree < n.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset Matrix
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q n t : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

def lowRows (t : ℕ) (x : Low n → S) (z : Point → S) : Low n → S :=
  fun i => (output t x z i.2).coeff i.1.val

def highRows (t : ℕ) (x : Low n → S) (z : Point → S) : Omitted → S :=
  fun i => (output t x z i.2).coeff (n + i.1.val)

/-- The two blocks together reproduce the output through degree n+4. -/
theorem output_truncation (t : ℕ) (x : Low n → S) (z : Point → S) (c : Point) :
    X^(n+5) ∣ output t x z c -
      (series (lowRows t x z) c + X^n * series (highRows t x z) c) := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, coeff_add, coeff_X_pow_mul', sub_eq_zero]
  by_cases h : n ≤ i
  · rw [ite_eq_left h, (degree_lt_iff_coeff_zero _ _).mp (series_degree _ _) i h, zero_add,
      series_coeff _ _ (⟨i-n,by omega⟩ : Fin 5)]
    simp only [highRows, Nat.add_sub_of_le h]
  · rw [ite_eq_right h, add_zero]
    exact (series_coeff (lowRows t x z) c (⟨i,by omega⟩ : Fin n)).symm

def partLow (t : ℕ) (x : ComponentLow Q t → S) (z : ComponentPoint Q → S) :
    ComponentLow Q t → S := fun i =>
  lowRows (componentType t i.1) (piece x i.1) (fun b => z ⟨i.1,b⟩) i.2

def partHigh (t : ℕ) (x : ComponentLow Q t → S) (z : ComponentPoint Q → S) :
    Tail Q := fun i =>
  highRows (componentType t i.1) (piece x i.1) (fun b => z ⟨i.1,b⟩) i.2

def distribute (Q t : ℕ) : (Point → S) →ₗ[S] (ComponentPoint Q → S) where
  toFun z i := distributed t z i.1 i.2
  map_add' x y := by funext i; simp [distributed,mul_add]
  map_smul' s x := by funext i; simp [distributed,mul_left_comm]

theorem series_add (x y : Low n → S) (c : Point) :
    series (x+y) c = series x c + series y c := by
  simp only [series_sum, Pi.add_apply, map_add, add_mul, sum_add_distrib]

theorem series_smul (s : S) (x : Low n → S) (c : Point) :
    series (s • x) c = C s * series x c := by
  simp only [series_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- Extract the large omitted rows directly from the five local tails. -/
def readTail (Q t : ℕ) : Tail Q →ₗ[S] (Omitted → S) where
  toFun v i := (combine t i.2 (tailPolys t i.2 v)).coeff (length Q t + i.1.val)
  map_add' x y := by
    funext ⟨i,c⟩
    have he : tailPolys t c (x+y) = fun r => tailPolys t c x r + tailPolys t c y r := by
      funext r
      rw [tailPolys, show tailPiece (x+y) r = tailPiece x r + tailPiece y r from rfl,
        series_add, mul_add]
      rfl
    simp only [he, combine_add, coeff_add, Pi.add_apply]
  map_smul' s v := by
    funext ⟨i,c⟩
    have he : combine t c (tailPolys t c (s • v)) =
        C s * combine t c (tailPolys t c v) := by
      rw [combine, combine, Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [tailPolys, show tailPiece (s • v) r = s • tailPiece v r from rfl, series_smul,
        tailPolys, mul_comp, mul_comp, C_comp, mul_comp]
      ac_rfl
    simp only [he, coeff_C_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

theorem joined_low (ht : t=1 ∨ t=2) (hQ : 0 < Q)
    (y : ComponentLow Q t → S) (c : Point) :
    combine t c (fun r => series (piece y r) c) =
      series ((separate target ht hQ).symm y) c := by
  rw [target_combine ht hQ, LinearEquiv.apply_symm_apply]

theorem reassembled_coeff (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (x : Low N → S) (z : Point → S) (c : Point) {i : ℕ} (hi : i < N+5) :
    let u := separate source ht (q_pos a) x
    let p := distribute q t z
    (output t x z c).coeff i =
      (series ((separate target ht (q_pos a)).symm (partLow t u p)) c +
        combine t c (tailPolys t c (partHigh t u p))).coeff i := by
  intro u p
  rw [output_coeff ht ha x z c hi, ← joined_low, ← combine_add]
  apply sub_eq_zero.mp
  rw [← coeff_sub]
  suffices hh : X^(N+5) ∣
      (combine t c (fun r =>
        output (componentType t r) (piece u r) (fun b => p ⟨r,b⟩) c)) -
      combine t c (fun r => series (piece (partLow t u p) r) c +
        tailPolys t c (partHigh t u p) r) from X_pow_dvd_iff.mp hh i hi
  rw [combine, combine, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  rw [← mul_sub, ← sub_comp]
  apply dvd_mul_of_dvd_right
  refine (variable_cut ht ha c r).trans ?_
  have he := map_dvd (compRingHom (localVariable q c))
    (output_truncation (componentType t r) (piece u r) (fun b => p ⟨r,b⟩) c)
  simp only [map_pow, coe_compRingHom, X_comp] at he
  exact he

theorem reassembled_low (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (x : Low N → S) (z : Point → S) :
    let u := separate source ht (q_pos a) x
    let p := distribute q t z
    lowRows t x z = (separate target ht (q_pos a)).symm
      (partLow t u p - correction t (q_pos a) (partHigh t u p)) := by
  intro u p
  funext ⟨i,c⟩
  have hd := corrected ht (partHigh t u p) c
  rw [joined_low ht (q_pos a)] at hd
  have h := X_pow_dvd_iff.mp hd i.val i.isLt
  rw [coeff_add, add_eq_zero_iff_eq_neg, series_coeff] at h
  change (output t x z c).coeff i.val = _
  rw [reassembled_coeff ht ha x z c (by omega)]
  rw [coeff_add, series_coeff, map_sub, Pi.sub_apply, sub_eq_add_neg]
  exact congrArg (_ + ·) h

theorem reassembled_high (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (x : Low N → S) (z : Point → S) :
    let u := separate source ht (q_pos a) x
    let p := distribute q t z
    highRows t x z = readTail q t (partHigh t u p) := by
  intro u p
  funext ⟨i,c⟩
  change (output t x z c).coeff (N+i.val) = _
  rw [reassembled_coeff ht ha x z c (by omega)]
  rw [coeff_add, (degree_lt_iff_coeff_zero _ _).mp (series_degree _ _) _ (Nat.le_add_right _ _),
    zero_add]
  rfl

end PaperLean.Five.System
