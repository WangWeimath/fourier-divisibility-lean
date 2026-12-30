module

public import PaperLean.LayerCoordinates
public import PaperLean.ConstantTerms
public import PaperLean.RawShifts
import Mathlib.Tactic.Ring

/-!
# Reading the untwisted boundary from first-order rows

The two projections are formed over the integral polynomial ring.
Cancellation of the common factor p takes place before reduction.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Finset Local Coordinates Connecting Matrix
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "π₀" => (C (p : R))

section
variable {S β : Type*} [CommRing S]

/-- Doubled finite rows and infinity row, in the original variable X. -/
def row (v : Fin n → (β → S) × S) (c : β) := 2 * poly (fun i => (v i).1 c)
def lastRow (v : Fin n → (β → S) × S) := 2 * poly (fun i => (v i).2)

theorem row_smul (a : S) (v : Fin n → (β → S) × S) (c : β) :
    row (a • v) c = C a * row v c := by
  change 2 * poly (a • (fun i => (v i).1 c)) = _
  rw [poly_smul, smul_eq_C_mul, mul_left_comm, row]

theorem lastRow_smul (a : S) (v : Fin n → (β → S) × S) :
    lastRow (a • v) = C a * lastRow v := by
  change 2 * poly (a • (fun i => (v i).2)) = _
  rw [poly_smul, smul_eq_C_mul, mul_left_comm, lastRow]

end

private def polyLin (p n : ℕ) [Fact p.Prime] : (Fin n → ZMod p) →ₗ[ZMod p] (ZMod p)[X] :=
  (degreeLT (ZMod p) n).subtype.comp (degreeLTEquiv (ZMod p) n).symm.toLinearMap

theorem read_pair (v : Fin n → Points p) :
    (2 * poly (fun i => moments p 1 (v i) 0), 2 * poly (fun i => moments p 1 (v i) 1)) =
      (∑ c, row v c, (∑ c, C c * row v c) + lastRow v) := by
  have h0 : (fun i => moments p 1 (v i) 0) = ∑ c : K, (fun i => (v i).1 c) := by
    funext i
    simp [moments]
  have h1 : (fun i => moments p 1 (v i) 1) =
      (∑ c : K, c • (fun i => (v i).1 c)) + (fun i => (v i).2) := by
    funext i
    simp [moments]
  rw [h0,h1]
  change (2 * polyLin p n _, 2 * polyLin p n _) = _
  rw [map_add, map_sum, map_sum, mul_add, mul_sum, mul_sum]
  refine Prod.ext rfl (congrArg (· + lastRow v) ?_)
  refine sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_C_mul, mul_left_comm]
  rfl

/-- A first-order comparison of individual rows. The corrections are
specified modulo p, so p² errors in the original matrix are permitted. -/
structure FirstOrder (q : ℕ) (u w : K → R) (f g : R[X])
    (z : Fin n → (K → R) × R) : Prop where
  finite : ∀ c, ∃ h : R[X],
    row z c = 2 * finiteConstant u w f g c + π₀ * h ∧
    h.map ρ = RawShifts.finite q n c (f.map ρ) (g.map ρ)
  infinity : ∃ h : R[X],
    lastRow z = 2 * infinityConstant u f g + π₀ * h ∧
    h.map ρ = RawShifts.infinity q (f.map ρ) (g.map ρ)

/-- Cancellation of the zeroth-order terms, including the finite
double sum, followed by division by p in the integral domain. -/
theorem first_order_moments {q : ℕ} {u w : K → R} {f g : R[X]}
    (hu : ∀ x, u (-x) = -u x) (hw : ∀ x, w (-x) = -w x)
    (hu' : ∀ x, ρ (u x) = x) (y : Fin n → (K → R) × R)
    (h : FirstOrder q u w f g ((p : R) • y)) :
    let v := fun i => (ρ ∘ (y i).1, ρ (y i).2)
    (∑ c, row v c, (∑ c, C c * row v c) + lastRow v) =
      (2*g.map ρ + ∑ c, RawShifts.finite q n c (f.map ρ) (g.map ρ),
       -(2*f.map ρ) + (∑ c, C c * RawShifts.finite q n c (f.map ρ) (g.map ρ)) +
          RawShifts.infinity q (f.map ρ) (g.map ρ)) := by
  choose E he he' using h.finite
  obtain ⟨D,hD,hD'⟩ := h.infinity
  simp only [row_smul] at he
  rw [lastRow_smul] at hD
  obtain ⟨h₀,h₁⟩ := constant_moments u w hu hw f g
  have hp : (π₀ : R[X]) ≠ 0 := C_ne_zero.mpr (NeZero.ne _)
  have a : (∑ c, row y c) = 2*g + ∑ c, E c := by
    apply mul_left_cancel₀ hp
    rw [mul_sum]
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h₀]
    ring
  have b : (∑ c, C (u c) * row y c) + lastRow y =
      -(2*f) + (∑ c, C (u c) * E c) + D := by
    apply mul_left_cancel₀ hp
    rw [mul_add, mul_sum, hD]
    have ht (c : K) : π₀ * (C (u c) * row y c) =
        2 * (C (u c) * finiteConstant u w f g c) + π₀ * (C (u c) * E c) := by
      rw [mul_left_comm, he]
      ring
    simp_rw [ht]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, eq_sub_of_add_eq h₁]
    ring
  have h2 : (2 : R[X]).map ρ = 2 := by
    change (Polynomial.mapRingHom ρ) 2 = 2
    rw [map_ofNat]
  have a' := congrArg (Polynomial.map ρ) a
  have b' := congrArg (Polynomial.map ρ) b
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg,
    map_C, hu', he', hD', row, lastRow, poly_map, h2] at a' b'
  exact Prod.ext a' b'

end PaperLean.Untwisted
