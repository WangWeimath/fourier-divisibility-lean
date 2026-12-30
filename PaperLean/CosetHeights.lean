module

public import PaperLean.EquationValues
public import PaperLean.CosetLevel
import Mathlib.Tactic.Ring

/-!
# The full polynomial degree range with integral representatives

The row and column sets here have one index at every copy, degree
and point, from degree zero through κ. The affine coset sum uses the
integral representatives constructed at level L. Only the basis
hypotheses remain to be supplied by the modular-symbol interpretation.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Polynomial Truncation
open Untwisted (Ix)
variable {p : ℕ} [hp : Fact p.Prime] {r L n a t κ : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)

/-- Each degree in the interval [0,κ] carries r copies of the point set.
The intended range has n ≤ κ. -/
abbrev WeightIndex (p r n κ : ℕ) :=
  (Ix p r n ⊕ (Fin r × Option (ZMod p))) ⊕ ((Fin r × Option (ZMod p)) × Fin (κ-n))

def weightDegree (p r n κ : ℕ) : WeightIndex p r n κ → ℕ :=
  degrees p r n (Fin r × Option (ZMod p)) (fun x => x.2.val)

set_option synthInstance.maxSize 512

theorem weight_card (p r : ℕ) [Fact p.Prime] (hn : n ≤ κ) :
    Fintype.card (WeightIndex p r n κ) = (p+1)*r*(κ+1) := by
  simp only [WeightIndex, Ix, Coordinates.Index, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_option, Fintype.card_fin, ZMod.card]
  calc
    _ = (p+1)*r*((κ-n)+n+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hn]

/-- In the original basis, apply the unsigned coset sum and then the
inverse of the basis change. -/
def cosetOperator (L r n κ : ℕ) (v : K → R)
    (B : Matrix (WeightIndex p r n κ) (WeightIndex p r n κ) R) :
    Matrix (WeightIndex p r n κ) (WeightIndex p r n κ) R :=
  B⁻¹ * values (p := p) (r := r) n κ (fun x : (Fin r × Option K) × Fin (κ-n) => x.2.val)
    (id : Fin r × Option K → Fin r × Option K) Prod.fst
    (fun b => (integralFamily L 2 v b).map (Int.castRingHom R))
    (fun b => (integralInverse L 2 v b).map (Int.castRingHom R))

theorem identity_action {I : Type*} [DecidableEq I] (p κ : ℕ) [Fact p.Prime] (e : I → ℕ) :
    PolynomialAction (1 : Matrix I I ℤ_[p]) e κ := by
  intro i j
  by_cases h : i = j
  · subst j
    refine ⟨1,fun _ => ⟨1,1,0,0,1,dvd_zero _⟩,?_⟩
    simp [actionEntry]
  · exact ⟨0,Fin.elim0,by simp [h]⟩

variable {B : Matrix (WeightIndex p r (p*p^a-t+1) κ) (WeightIndex p r (p*p^a-t+1) κ) ℤ_[p]}

theorem coset_untwisted (hp5 : 5 ≤ p) (hpL : Nat.Coprime L p)
    (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t)
    (act : PolynomialAction B (weightDegree p r N κ) κ) (unit : IsUnit B.det) :
    Height (cosetOperator L r N κ Reciprocal.lift B) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  unfold weightDegree at act
  apply values_untwisted (m := id) (l := Prod.fst) hp5 ht htq hn hw hk act unit
    (integralFamily_at 2 Reciprocal.lift Reciprocal.lift_zero hpL)
  exact B.mul_nonsing_inv_cancel_left _ unit

theorem coset_quadratic (hp5 : 5 ≤ p) (hpL : Nat.Coprime L p)
    (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p = 5 → 3 ≤ t)
    (hn : N ≤ κ) (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = (p-1)/2)
    (act : PolynomialAction B (weightDegree p r N κ) κ) (unit : IsUnit B.det) :
    Height (cosetOperator L r N κ teich B) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  have hz : teich (0 : K) = 0 := by simp [teich, Pairing.lift, zero_pow hp.out.ne_zero]
  unfold weightDegree at act
  apply values_quadratic (m := id) (l := Prod.fst) hp5 ht htq hex hn hw hk act unit
    (integralFamily_at 2 teich hz hpL)
  exact B.mul_nonsing_inv_cancel_left _ unit

end PaperLean.LocalMatrix
