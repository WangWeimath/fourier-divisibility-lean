module

public import PaperLean.Canonical
public import PaperLean.Symmetry

/-!
# Entries of the local matrix in the original monomial basis

The lift u is applied to each point separately. In particular the
denominator in a finite entry uses u b - u c. The two twists used in the
appendices are the constant function 1 and the lifted Legendre symbol.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Matrix Coordinates Untwisted Connecting
variable {p : ℕ} [Fact p.Prime] {r n a t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Coefficients of the three nonzero cases of equation local.
The reciprocal of a nonunit in the integral ring is taken to be zero. -/
def entry (u χ : K → R) (t : ℕ) : Symmetry.Index p → Symmetry.Index p → R
  | (i, some c), (j, some b) =>
    if b = c then 0 else
      χ (b-c) * ((Denominator.binom (t+j) i : R) * (-1)^i *
        (Ring.inverse (u b-u c))^(t+j+i))
  | (i, some c), (j, none) => ((C (u c)-X)^j).coeff i
  | (i, none), (j, some b) =>
    if j ≤ i then χ (-1) * ((-1 : R)^(t+j) *
      (Denominator.binom (t+j) (i-j) : R) * (u b)^(i-j)) else 0
  | (_, none), (_, none) => 0

/-- The low block of the direct sum of r copies of the local matrix. -/
def block (u χ : K → R) (t r n : ℕ) : Square p r n :=
  Matrix.of fun x y => if x.1 = y.1 then
    entry u χ t (x.2.1.val, x.2.2) (y.2.1.val, y.2.2) else 0

/-- The untwisted local matrix with the symmetric integer representatives
fixed in Appendix A.1. -/
def T (p r n t : ℕ) [Fact p.Prime] : Square p r n :=
  block Reciprocal.lift (fun _ => 1) t r n

theorem inverse_red {u : K → R} (hu : ∀ z, ρ (u z) = z) {b c : K} (h : b ≠ c) :
    ρ (Ring.inverse (u b-u c)) = (b-c)⁻¹ := by
  have hunit := (unit_iff (u b-u c)).mpr (by rw [map_sub, hu, hu]; exact sub_ne_zero.mpr h)
  have he := congrArg ρ (Ring.inverse_mul_cancel _ hunit)
  rw [map_mul, map_sub, hu, hu, map_one] at he
  exact eq_inv_of_mul_eq_one_left he

/-- Substitution sends the ideal (X-c)^n to (X^n). Thus the first n
coefficients after substitution are unchanged by taking the remainder. -/
theorem coeff_cut {S : Type*} [CommRing S] (c : S) (f : S[X]) {i n : ℕ} (hi : i < n) :
    ((f %ₘ (X-C c)^n).comp (C c-X)).coeff i = (f.comp (C c-X)).coeff i := by
  have he := congrArg (fun g : S[X] => (g.comp (C c-X)).coeff i)
    (modByMonic_add_div f ((X-C c)^n))
  have hs : ((X-C c)^n).comp (C c-X) = X^n * (-1 : S[X])^n := by
    rw [pow_comp, sub_comp, X_comp, C_comp, show C c-X-C c = X*(-1) by ring, mul_pow]
  simp only [add_comp, mul_comp, hs, coeff_add, mul_assoc, coeff_X_pow_mul',
    ite_eq_right hi.not_ge, add_zero] at he
  exact he

/-- Recover a finite entry of the undoubled canonical action, before
truncation, from the variable z=c-X. -/
theorem finite_action (a : ℕ) (x : Input p r n) (α : Fin r) (c : K) (i : Fin n) :
    (canonical p r n a *ᵥ x) (α,i,some c) =
      ((top x α + ∑ b : K, C (Reciprocal.weight a (b-c)) *
        Denominator.series a (Reciprocal.lift ((b-c)⁻¹)) (X-C (Reciprocal.lift c)) *
          H x α b).comp (C (Reciprocal.lift c)-X)).coeff i.val := by
  let y := canonical p r n a *ᵥ x
  let v := fun j => y (α,j,some c)
  have h : substitute (Reciprocal.lift c) n v =
      fun j : Fin n => (finitePolynomial a α c x).coeff j.val := by
    funext j
    exact congrArg (fun w => (w (α,j)).1 c) (canonical_action a x)
  have hv := congrFun (substitute_inv (Reciprocal.lift c) v) i
  rw [h] at hv
  let f : degreeLT R n :=
    ⟨finitePolynomial a α c x, mem_degreeLT.mpr (degree_finitePolynomial _ _ _ _)⟩
  have hf : poly (fun j : Fin n => (finitePolynomial a α c x).coeff j.val) =
      finitePolynomial a α c x := congrArg Subtype.val ((degreeLTEquiv R n).symm_apply_apply f)
  change v i = _
  rw [← hv]
  change (poly (fun j : Fin n => (finitePolynomial a α c x).coeff j.val) |>.comp
    (C (Reciprocal.lift c)-X) |>.coeff i.val) = _
  rw [hf]
  exact coeff_cut _ _ i.isLt

theorem infinity_action (a : ℕ) (x : Input p r n) (α : Fin r) (i : Fin n) :
    (canonical p r n a *ᵥ x) (α,i,none) =
      (infinityPolynomial a α x).coeff (n-1-i.val) := by
  have he := congrArg (fun w => (w (α,i.rev)).2) (canonical_action a x)
  change (canonical p r n a *ᵥ x) (α,i.rev.rev,none) =
    (infinityPolynomial a α x).coeff i.rev.val at he
  rw [Fin.rev_rev, show i.rev.val = n-1-i.val by simp [Nat.sub_sub, Nat.add_comm 1]] at he
  exact he

/-- A basis input at a finite point has a single nonzero H-polynomial. -/
theorem H_single (α β : Fin r) (j : Fin n) (z : Option K) (b : K) :
    H (Pi.single (β,j,z) 1) α b =
      if α = β ∧ some b = z then (C (Reciprocal.lift b)-X)^(n-1-j.val) else 0 := by
  unfold H
  rw [source_finite]
  by_cases h : α = β <;> by_cases hb : some b = z <;>
    simp [Pi.single_apply, h, hb, Nat.sub_sub, Nat.add_comm 1]

theorem top_single (α β : Fin r) (j : Fin n) (z : Option K) :
    top (Pi.single (β,j,z) 1) α =
      if α = β ∧ none = z then X^j.val else 0 := by
  unfold top
  rw [source_infinity]
  by_cases h : α = β <;> by_cases hb : none = z <;> simp [Pi.single_apply, h, hb]

/-- The input at infinity has no denominator. -/
theorem canonical_last_column (a : ℕ) (α β : Fin r) (i j : Fin n) (c : Option K) :
    canonical p r n a (α,i,c) (β,j,none) =
      if α = β then entry Reciprocal.lift (fun _ => 1) t (i.val,c) (j.val,none) else 0 := by
  cases c with
  | none =>
    have hh := infinity_action a (Pi.single (β,j,none) 1) α i (p := p)
    rw [mulVec_single_one] at hh
    simpa [col, infinityPolynomial, H_single, entry] using hh
  | some c =>
    have hh := finite_action a (Pi.single (β,j,none) 1) α c i
    rw [mulVec_single_one] at hh
    by_cases h : α = β <;> simpa [col, H_single, top_single, entry, h, pow_comp] using hh

end PaperLean.LocalMatrix
