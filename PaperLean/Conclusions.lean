module

public import PaperLean.Area
public import PaperLean.AppendixB
public import PaperLean.FiveAssembly

/-!
# Local conclusions of Appendices A and B

The model B U = diag(p^e) V and the identification of the divided
matrix with the integral blocks are mathematical inputs. All height
statements use coefficients of det(1-X U) in the original basis.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Matrix Polynomial Connecting
variable {p : ℕ} [Fact p.Prime] {I J H : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

def divided (B V : Matrix I I R) (e w : I → ℕ) (s : ℕ) : Matrix I I R[X] :=
  Matrix.of fun i j => C ((p : R)^(e i-w i) * V i j) -
    X * C ((p : R)^(s-w i) * B i j)

theorem divide_rows {U B V : Matrix I I R} {s : ℕ} {e w : I → ℕ}
    (hu : B * U = diagonal (fun i => (p : R)^e i) * V)
    (hw : ∀ i, w i ≤ e i ∧ w i ≤ s) :
    RowDivision U B s w (divided B V e w s) := by
  unfold RowDivision
  rw [Matrix.mul_sub, ← Matrix.map_mul, hu, Matrix.mul_smul, Matrix.mul_one]
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply,
    diagonal_mul, diagonal_mul, divided, of_apply, mul_sub, mul_left_comm _ X,
    ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    Nat.add_sub_of_le (hw i).1, Nat.add_sub_of_le (hw i).2, map_mul, map_mul]
  ac_rfl

local notation "Ω" => ((I ⊕ J) ⊕ H)

/-- Concrete row data and the two alternatives from lemma local-determinant. -/
structure Model (U : Matrix Ω Ω R) (A : Matrix I I R) (r n : ℕ) where
  B : Matrix Ω Ω R
  V : Matrix Ω Ω R
  e : Ω → ℕ
  hb : IsUnit B.det
  action : B * U = diagonal (fun i => (p : R)^e i) * V
  counts : Counts (fun i => min (e i) n) ((p+1)*r) n n
  rows : Rows p I J H
  blocks : divided B V e (fun i => min (e i) n) n = original rows A
  middle : IsUnit rows.B.det
  tail : IsUnit rows.E.det
  cutoff : (∃ V₀, rows.V = A * V₀) ∨ rows.Y.map ρ * rows.L.map ρ = 0

variable {U : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]} {A : Matrix I I ℤ_[p]}
    {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)} {hA : Presents A F} {r a t q n : ℕ}

theorem model_division (m : Model U A r n) :
    RowDivision U m.B n (fun i => min (m.e i) n) (original m.rows A) := by
  rw [← m.blocks]
  exact divide_rows m.action (fun i => ⟨min_le_left _ _, min_le_right _ _⟩)

theorem untwisted_area (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (data : AppendixA.Expansion hA r a t) (m : Model U A r (p*p^a-t+1)) :
    let n := p*p^a-t+1
    Height U n ((↑((p+1)*r * (n*(n+1)/2)) : ℤ) - ↑(2*r*n)) := by
  exact localarea m.counts m.hb (model_division m)
    (AppendixA.exact_loss hp5 ht htq data m.rows m.middle m.tail m.cutoff)

theorem quadratic_area (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q)
    (data : AppendixB.Expansion hA r ((p+1)/2) q t) (m : Model U A r (p*q-t+1)) :
    let n := p*q-t+1
    Height U n ((↑((p+1)*r * (n*(n+1)/2)) : ℤ) - ↑(r*((p+1)/2+1)*n)) := by
  have hg := (AppendixB.exact_loss hp5 ht htq data m.rows m.middle m.tail m.cutoff).2.2
  have htgt := target le_rfl m.counts m.hb (model_division m) hg
  rw [triangle] at htgt
  exact htgt

end PaperLean.Truncation

namespace PaperLean.Five
open Matrix Truncation
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "Q" => ℚ_[5]
local notation "K" => ZMod 5
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[5] →+* ZMod 5))
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
open Polynomial
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Area and an explicit linear bound at the exceptional radius. -/
theorem exceptional_area {A : Matrix I I R} {M N : Matrix (I ⊕ J) (I ⊕ J) R[X]}
    {Z : Matrix J I Q[X]} {H : Matrix J J Q} {B : Matrix I I (ZMod 625)}
    {U B₀ : Matrix (I ⊕ J) (I ⊕ J) R} {n D : ℕ} {w : I ⊕ J → ℕ}
    (hB : A.map φ * B = (25 : ZMod 625) • (1 : Matrix I I (ZMod 625)))
    (hh : IsUnit H.det) (he : changes A M N Z H)
    (L : Matrix I I K[X]) (T : Matrix I J K[X]) (D₀ E : Matrix J J K) (hE : E.det ≠ 0)
    (hN : N.map σ = fromBlocks (1 - (X : K[X]) • L) T 0
      (D₀.map C - (X : K[X]) • E.map C))
    (hw : Counts w D n (n+1)) (hb : IsUnit B₀.det)
    (hm : RowDivision U B₀ (n+1) w M) (hc : Fintype.card I = D*n) :
    Height U (n+1) ((↑(D * ∑ j ∈ Finset.range n, (n+1-j)) : ℤ) - A.det.valuation) ∧
    A.det.valuation ≤ 2*D*n := by
  obtain ⟨hg,hv⟩ := gauss_bound hB hh he L T D₀ E hE hN
  rw [hc, ← Nat.mul_assoc] at hv
  exact ⟨target (by omega) hw hb hm hg, hv⟩

end PaperLean.Five
