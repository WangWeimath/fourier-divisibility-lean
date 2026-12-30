module

public import PaperLean.WeightHeights
public import PaperLean.FullHeights
public import PaperLean.Representatives

/-!
# The signed operator of equation values

Given the two-by-two representative matrices, we form the polynomial
action of g_b⁻¹ g_c g₀, include the row sign, multiply by the diagonal
degree factors, and invert the change of basis. The main results require
no separate assertions about the resulting low block or boundary rows.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Truncation
open Untwisted (Ix)
variable {p : ℕ} [hp : Fact p.Prime] {r n a t κ : ℕ}
  {J H : Type*} {h : H → ℕ}
  {m : J → Fin r × Option (ZMod p)} {l : H → Fin r × Option (ZMod p)}
  {u : ZMod p → ℤ_[p]} {g ginv : Option (ZMod p) → Mat2 p}

local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)
local notation "Ω" => ((Ix p r N ⊕ J) ⊕ H)

/-- An explicit family of representatives over the local ring. -/
def standard (u : K → R) : Option K → Mat2 p
  | none => 1
  | some b => !![u b,-1;1,0]

def standardInv (u : K → R) : Option K → Mat2 p
  | none => 1
  | some b => !![0,1;-1,u b]

theorem standard_representatives (hz : u 0 = 0) :
    Representatives u (standard u) (standardInv u) where
  zero := hz
  infinity := by simp [standard]
  finite b := by
    rw [standard, Matrix.eta_fin_two ((!![u b,-1;1,0] : Mat2 p).map
      (PadicInt.toZModPow (p := p) 2))]
    simp
  inverse b := by
    cases b with
    | none => simp [standard, standardInv]
    | some b =>
      rw [standard, standardInv, Matrix.mul_fin_two, Matrix.one_fin_two]
      simp

/-- Entry before degree scaling. Equal source and target points give
zero, as do entries between distinct copies. -/
def signedEntry (κ : ℕ) (g ginv : Option K → Mat2 p) (x y : Symmetry.Index p) : R :=
  if y.2 = x.2 then 0 else
    (-1 : R)^(κ+x.1) *
      (actionPolynomial (ginv y.2 * g x.2 * g (some 0)) κ y.1).coeff x.1

def signedMatrix (n κ : ℕ) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) (g ginv : Option K → Mat2 p) :
    Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) R :=
  Matrix.of fun i j =>
    let x := address n h m l i
    let y := address n h m l j
    if x.1 = y.1 then signedEntry κ g ginv x.2 y.2 else 0

theorem Representatives.signed_agreement (hg : Representatives u g ginv) (hn : n ≤ κ)
    (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K) :
    PositiveAgreement (signedMatrix n κ h m l g ginv) h m l u κ := by
  intro i j _ hj
  have hy : (address n h m l j).2.1 ≤ κ := by rw [address_degree]; omega
  simp only [signedMatrix, Matrix.of_apply, apply_ite (PadicInt.toZModPow (p := p) 2), map_zero]
  split
  · unfold signedEntry
    split
    · rename_i he
      rw [he]
      cases (address n h m l i).2.2 <;> simp [positive]
    · rename_i hne
      exact hg.signed_coeff hy _ hne
  · rfl

variable [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

/-- The matrix B⁻¹ diag(p^e) V associated to the chosen representatives. -/
def operator (κ : ℕ) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) (g ginv : Option K → Mat2 p)
    (B : Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) R) :=
  B⁻¹ * scaled h (signedMatrix n κ h m l g ginv)

theorem operator_untwisted {B : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (m : J → Fin r × Option K) (l : H → Fin r × Option K)
    (hg : Representatives Reciprocal.lift g ginv) :
    Height (operator κ h m l g ginv B) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  apply untwisted_weight_height hp5 ht htq hn hw hk act unit _
    (hg.signed_agreement hn h m l)
  exact B.mul_nonsing_inv_cancel_left _ unit

theorem operator_quadratic {B : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p = 5 → 3 ≤ t)
    (hn : N ≤ κ) (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = (p-1)/2)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (m : J → Fin r × Option K) (l : H → Fin r × Option K)
    (hg : Representatives teich g ginv) :
    Height (operator κ h m l g ginv B) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  apply quadratic_weight_height hp5 ht htq hex hn hw hk act unit _
    (hg.signed_agreement hn h m l)
  exact B.mul_nonsing_inv_cancel_left _ unit

end PaperLean.LocalMatrix
