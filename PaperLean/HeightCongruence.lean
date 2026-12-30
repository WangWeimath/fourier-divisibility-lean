module

public import PaperLean.RowBounds

/-!
# Finite precision for the height on a disc

A sufficiently high coefficient cannot contribute a positive
maximum. For all remaining coefficients the precision can be
bounded by a quantity depending only on the row weights and
the radius, uniformly in the size of the matrix.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Radius

open Matrix Finset Truncation Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s m h : ℕ} {x y : ℤ}

local notation "π" => (PadicInt.toZModPow (p := p) m)
local notation "πX" => (Polynomial.mapRingHom π)

/-- A congruence beyond the valuation of a nonzero coefficient
preserves both its support and its valuation. -/
theorem valuation_eq {a b : O} (he : π a = π b) (ha : a ≠ 0) (hv : a.valuation < m) :
    b ≠ 0 ∧ a.valuation = b.valuation := by
  have hd : (p : O)^m ∣ a-b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, he, sub_self]
  have hn : ¬ (p : O)^(a.valuation+1) ∣ b := by
    intro hb
    have h := (pow_dvd_pow (p : O) hv).trans hd
    have hu := (dvd_sub_left hb).mp h
    have := (dvd_iff ha _).mp hu
    omega
  have hb : b ≠ 0 := by intro h; rw [h] at hn; exact hn (dvd_zero _)
  have hu : (p : O)^a.valuation ∣ b := (dvd_sub_right ((dvd_iff ha _).mpr le_rfl)).mp
    ((pow_dvd_pow _ hv.le).trans hd)
  rw [dvd_iff hb] at hu hn
  exact ⟨hb,by omega⟩

theorem le_of_congruent {A : Matrix I I O} {B : Matrix J J O} {e : I → ℕ}
    (hA : RowsAt A e) (hm : Cost e (s+1)*s ≤ m)
    (he : πX A.charpolyRev = πX B.charpolyRev)
    (ha : Height A s x) (hb : Height B s y) : x ≤ y := by
  by_cases hx : x ≤ 0
  · exact hx.trans (nonneg hb)
  obtain ⟨j,hj,ej⟩ := ha.2
  have hv := (dvd_iff hj _).mp (coefficient_bound hA (s+1) j)
  rw [Nat.mul_add, Nat.mul_one] at hv
  have hj' : j ≤ Cost e (s+1) := by omega
  have hjs := (Nat.mul_le_mul_right s hj').trans hm
  have hc := congrArg (fun f : (ZMod (p^m))[X] => f.coeff j) he
  simp only [coe_mapRingHom, coeff_map] at hc
  obtain ⟨hn,hh⟩ := valuation_eq hc hj (by omega)
  have := hb.1 j hn
  omega

theorem transfer {A : Matrix I I O} {B : Matrix J J O} {e : I → ℕ} {d : J → ℕ}
    (hA : RowsAt A e) (hB : RowsAt B d) (ha : Cost e (s+1)*s ≤ m)
    (hb : Cost d (s+1)*s ≤ m) (he : πX A.charpolyRev = πX B.charpolyRev)
    (hx : Height A s x) : Height B s x := by
  obtain ⟨y,hy⟩ := height_exists B s
  rw [le_antisymm (le_of_congruent hA ha he hx hy) (le_of_congruent hB hb he.symm hy hx)]
  exact hy

theorem map_rev (A : Matrix I I O) :
    πX A.charpolyRev = (A.map π).charpolyRev := by
  rw [charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply, charpolyRev]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [h, Matrix.smul_apply, coe_mapRingHom]

theorem rev_eq {A B : Matrix I I O} (he : A.map π = B.map π) :
    πX A.charpolyRev = πX B.charpolyRev := by rw [map_rev, map_rev, he]

end PaperLean.Radius
