module

public import PaperLean.RowBounds
import Mathlib.Tactic.Ring

/-!
# Products and shifts of coefficient heights

We divide a polynomial by the common power of p in its coefficients.
The reduction of the quotient is nonzero. Products stay nonzero over
the residue field, which proves additivity of the Gauss valuations.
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

theorem primitive {f : O[X]} (h : GaussExact f m) :
    ∃ g : O[X], f = C ((p : O)^m) * g ∧ g.map ρ ≠ 0 := by
  have hd : C ((p : O)^m) ∣ f := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : f.coeff j = 0
    · rw [hj]; exact dvd_zero _
    exact (dvd_iff hj _).mpr (h.1 j hj)
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,hg,?_⟩
  obtain ⟨j,hj,he⟩ := h.2
  rw [hg, coeff_C_mul] at hj he
  have hn := (mul_ne_zero_iff.mp hj).2
  rw [PadicInt.valuation_p_pow_mul _ _ hn] at he
  intro hz
  have hc := congrArg (fun f : K[X] => f.coeff j) hz
  rw [coeff_map, coeff_zero, Connecting.zero_iff_dvd] at hc
  have hv := (dvd_iff hn 1).mp (by simpa using hc)
  omega

theorem gauss_product {f g : O[X]} (hf : GaussExact f m) (hg : GaussExact g h) :
    GaussExact (f*g) (m+h) := by
  obtain ⟨u,hu,hu'⟩ := primitive hf
  obtain ⟨v,hv,hv'⟩ := primitive hg
  have he : f*g = u*v*C ((p : O)^(m+h)) := by
    rw [hu,hv,pow_add,map_mul]
    ac_rfl
  rw [he]
  have hh := gauss_mul_constant (pow_ne_zero (m+h) (NeZero.ne (p : O)))
    (show (u*v).map ρ ≠ 0 from by rw [Polynomial.map_mul]; exact mul_ne_zero hu' hv')
  rwa [PadicInt.valuation_pow, PadicInt.valuation_p, mul_one] at hh

theorem blocks {A : Matrix I I O} {B : Matrix J J O} (T : Matrix I J O)
    (ha : Height A s x) (hb : Height B s y) :
    Height (fromBlocks A T 0 B) s (x+y) := by
  obtain ⟨a,hm⟩ := gauss_exists _ (scaled_ne A s)
  obtain ⟨b,hn⟩ := gauss_exists _ (scaled_ne B s)
  rw [unique ha (height_of_scaled A s a hm), unique hb (height_of_scaled B s b hn)]
  have he : GaussExact ((fromBlocks A T 0 B).charpoly.comp (C ((p : O)^s)*X)) (a+b) := by
    rw [charpoly_fromBlocks_zero₂₁, mul_comp]
    exact gauss_product hm hn
  have ht := height_of_scaled _ s (a+b) he
  rw [Fintype.card_sum, Nat.add_mul] at ht
  convert ht using 1
  push_cast
  omega

theorem charpoly_scale (A : Matrix I I O) (a : O) :
    (a • A).charpolyRev = A.charpolyRev.comp (C a*X) := by
  change _ = compRingHom (C a*X) A.charpolyRev
  rw [charpolyRev,charpolyRev,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i=j <;> simp [h, Matrix.smul_apply, coe_compRingHom] <;> ring

theorem shift {A : Matrix I I O} (ha : Height A s x) (h : ℕ) :
    Height ((p : O)^h • A) (s+h) x := by
  have he (i : ℕ) (hi : A.charpolyRev.coeff i ≠ 0) :
      (((p : O)^h • A).charpolyRev.coeff i) ≠ 0 ∧
      (((p : O)^h • A).charpolyRev.coeff i).valuation =
        (A.charpolyRev.coeff i).valuation + i*h := by
    rw [charpoly_scale, comp_C_mul_X_coeff]
    have hn : ((p : O)^h)^i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (NeZero.ne _))
    rw [PadicInt.valuation_mul hi hn, PadicInt.valuation_pow, PadicInt.valuation_pow,
      PadicInt.valuation_p, mul_one]
    exact ⟨mul_ne_zero hi hn,rfl⟩
  constructor
  · intro i hi
    have hf : A.charpolyRev.coeff i ≠ 0 := by
      rw [charpoly_scale, comp_C_mul_X_coeff] at hi
      exact (mul_ne_zero_iff.mp hi).1
    have hu := ha.1 i hf
    rw [(he i hf).2, Nat.mul_add]
    omega
  · obtain ⟨i,hi,hh⟩ := ha.2
    refine ⟨i,(he i hi).1,?_⟩
    rw [(he i hi).2, Nat.mul_add]
    omega

end PaperLean.Radius
