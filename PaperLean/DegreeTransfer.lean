module

public import PaperLean.ClassicalFactors
import Mathlib.Tactic.Ring

/-!
# Bounding the residual degree by the dimension difference

The two copies may be established after extension of scalars.
Divisibility descends to the base field. Invertibility on the old
and new subspaces gives the full degree of their reversed
characteristic polynomials.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Transfer

open Matrix Finset Polynomial

variable {p κ s n : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "normQ" => (NormedField.toAbsoluteValue ℚ_[p])
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


section Field

variable {R : Type*} [Field R]

theorem degree_le (T : Matrix I I R) : T.charpolyRev.natDegree ≤ Fintype.card I := by
  rw [← reverse_charpoly,← T.charpoly_natDegree_eq_dim]
  exact reverse_natDegree_le _

theorem full_degree (T : Matrix I I R) (h : T.det ≠ 0) :
    T.charpolyRev.natDegree = Fintype.card I := by
  refine le_antisymm (degree_le T) (le_natDegree_of_ne_zero ?_)
  rw [← reverse_charpoly,coeff_reverse,charpoly_natDegree_eq_dim,revAt_le le_rfl,tsub_self]
  intro he
  apply h
  rw [det_eq_sign_charpoly_coeff,he,mul_zero]

theorem old_invertible (T : Matrix I I R) {z : R} (hz : z ≠ 0) :
    (old T z).det ≠ 0 := by
  let B := fromBlocks (0 : Matrix I I R) ((-z)⁻¹ • (1 : Matrix I I R))
    (1 : Matrix I I R) (-((-z)⁻¹ • T))
  have he : old T z * B = 1 := by
    dsimp only [old,B]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,
      add_zero,zero_add,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hz),
      one_smul,add_neg_cancel,fromBlocks_one]
  exact det_ne_zero_of_right_inverse he

theorem new_invertible (B : Matrix J J R) {z : R} (hz : z ≠ 0)
    (hb : B*B=z • (1 : Matrix J J R)) : B.det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det hb
  rw [det_mul,h,zero_mul,det_smul,det_one,mul_one] at he
  exact pow_ne_zero _ hz he.symm

theorem rev_ne (T : Matrix I I R) : T.charpolyRev ≠ 0 := by
  intro he
  have hh := T.eval_charpolyRev
  rw [he,eval_zero] at hh
  exact zero_ne_one hh

end Field

def oldPart (κ : ℕ) (a : Q) (T : Matrix I I Q) :=
  a⁻¹ • old T (a*(p : Q)^(κ+1))

def levelSeries (κ : ℕ) (a : Q) (T : Matrix I I Q) (B : Matrix J J Q) :=
  (oldPart κ a T).charpolyRev * B.charpolyRev

theorem norm_parameter (a : Q) (ha : ‖a‖ = 1) (κ : ℕ) :
    ‖a*(p : Q)^κ‖ = (p : ℝ)^(-(κ : ℤ)) := by
  rw [norm_mul,ha,one_mul,Padic.norm_p_pow]

theorem degree_series (T : Matrix I I Q) (B : Matrix J J Q) {a : Q} (ha : ‖a‖ = 1)
    (hb : B*B=(a⁻¹*(p : Q)^κ) • (1 : Matrix J J Q)) :
    (levelSeries κ a T B).natDegree = 2*Fintype.card I + Fintype.card J := by
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hp' : (p : Q) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ho : (oldPart κ a T).det ≠ 0 := by
    rw [oldPart,det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha'))
      (old_invertible _ (mul_ne_zero ha' (pow_ne_zero _ hp')))
  have hh := new_invertible B (mul_ne_zero (inv_ne_zero ha') (pow_ne_zero _ hp')) hb
  rw [levelSeries,natDegree_mul (rev_ne _) (rev_ne _),full_degree _ ho,full_degree _ hh,
    Fintype.card_sum,two_mul]

variable {b m : ℕ}

/-- Descent of the squared divisor and recovery of all residual data. -/
theorem factors_of_dvd {E : Type*} [Field E] (σ : Q →+* E)
    (T : Matrix I I Q) (B : Matrix (Fin m) (Fin m) Q) {a : Q} (ha : ‖a‖ = 1)
    (hb : B*B=(a⁻¹*(p : Q)^κ) • (1 : Matrix (Fin m) (Fin m) Q))
    {S : Q[X]} (hs : S ≠ 0)
    (hsize : S.natDegree ≤ 2*(2*Fintype.card I+m)+b)
    (hd : ((levelSeries κ a T B).map σ)^2 ∣ S.map σ) :
    Nonempty (Factors κ b T S) := by
  rw [← Polynomial.map_pow,Polynomial.map_dvd_map'] at hd
  obtain ⟨R,he⟩ := hd
  have hne := hs
  rw [he] at hne
  have hh := ne_zero_and_ne_zero_of_mul hne
  have hdeg := degree_series T B ha hb
  rw [Fintype.card_fin] at hdeg
  rw [he,natDegree_mul hh.1 hh.2,natDegree_pow,hdeg] at hsize
  have hi : ‖a⁻¹‖ = 1 := by rw [norm_inv,ha,inv_one]
  exact ⟨⟨a⁻¹,a*(p : Q)^(κ+1),a⁻¹*(p : Q)^κ,m,B,R,hi,
    norm_parameter a ha _,norm_parameter a⁻¹ hi _,hb,by omega,he⟩⟩

end PaperLean.Transfer
