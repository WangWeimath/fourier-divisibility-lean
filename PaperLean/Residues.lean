module

public import PaperLean.AppendixB

/-!
# Coefficient coordinates for the residue filtration

At a cutoff of length `n`, the terms in residue class `i` have exponents
`j*q+i < n`. The corresponding polynomial has length `(n-1-i)/q+1`.
The linear equivalence below uses the coefficients in their original order
within each class, and reconstructs the input by summing `X^i fᵢ(X^q)`.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Residues

open Polynomial Finset Graded

variable {p q n : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- The local index `j` fits precisely when its global exponent is below the cutoff. -/
theorem index_lt_iff (hq : q ≤ n) (hpos : 0 < q) (i : Fin q) (j : ℕ) :
    j < (n-1-i.val)/q+1 ↔ j*q+i.val < n := by
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos]
  omega

/-- Index a coefficient in the original array by residue and quotient. -/
def index (hq : q ≤ n) (hpos : 0 < q) (i : Fin q) (j : Fin ((n-1-i.val)/q+1)) : Fin n :=
  ⟨j.val*q+i.val, (index_lt_iff hq hpos i j.val).mp j.isLt⟩

/-- The coefficient of exponent `j*q+i` receives a contribution only from class `i`. -/
theorem sum_embed_coeff (hpos : 0 < q) (f : Fin q → K[X]) (i : Fin q) (j : ℕ) :
    (∑ a, embedLayer p q a.val (f a)).coeff (j*q+i.val) = (f i).coeff j := by
  rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
  · exact embed_coeff _ hpos _ _
  · intro a _ h
    apply embed_off _ a.isLt
    rw [mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    exact fun he => h (Fin.ext he.symm)

private theorem decompose (q m : ℕ) : m / q * q + m % q = m := by
  rw [mul_comm, Nat.div_add_mod]

/-- Group an array of coefficients according to the exponent modulo `q`. -/
def split (p : ℕ) [Fact p.Prime] (q n : ℕ) (hq : q ≤ n) (hpos : 0 < q) :
    (Fin n → ZMod p) ≃ₗ[ZMod p]
      ((i : Fin q) → degreeLT (ZMod p) ((n-1-i.val)/q+1)) where
  toFun x i := (degreeLTEquiv (ZMod p) _).symm (fun j => x (index hq hpos i j))
  invFun f m := (∑ i, embedLayer p q i.val (f i).val).coeff m.val
  map_add' x y := by
    funext i
    exact map_add (degreeLTEquiv (ZMod p) _).symm
      (fun j => x (index hq hpos i j)) (fun j => y (index hq hpos i j))
  map_smul' a x := by
    funext i
    exact map_smul (degreeLTEquiv (ZMod p) _).symm a (fun j => x (index hq hpos i j))
  left_inv x := by
    funext m
    let i : Fin q := ⟨m.val % q, Nat.mod_lt _ hpos⟩
    let j : Fin ((n-1-i.val)/q+1) :=
      ⟨m.val/q, (index_lt_iff hq hpos i _).mpr (by
        change m.val/q*q + m.val%q < n
        rw [decompose]
        exact m.isLt)⟩
    let f := fun a : Fin q =>
      (degreeLTEquiv (ZMod p) _).symm (fun b => x (index hq hpos a b))
    have he : index hq hpos i j = m := Fin.ext (decompose _ _)
    change (∑ a, embedLayer p q a.val (f a).val).coeff m.val = x m
    have hidx : j.val*q+i.val = m.val := congrArg Fin.val he
    rw [← hidx, sum_embed_coeff hpos (fun a => (f a).val) i]
    change degreeLTEquiv (ZMod p) _ (f i) j = _
    unfold f
    rw [LinearEquiv.apply_symm_apply, he]
  right_inv f := by
    funext i
    apply (degreeLTEquiv (ZMod p) _).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact sum_embed_coeff hpos (fun a => (f a).val) i j.val

/-- Read a layer coefficient at the corresponding global index. -/
theorem split_coeff (hq : q ≤ n) (hpos : 0 < q) (x : Fin n → K)
    (i : Fin q) (j : Fin ((n-1-i.val)/q+1)) :
    (split p q n hq hpos x i).val.coeff j.val = x (index hq hpos i j) := by
  exact congrFun ((degreeLTEquiv K _).apply_symm_apply
    (fun b => x (index hq hpos i b))) j

/-- Equality of the full polynomials, including coefficients beyond the cutoff. -/
theorem split_reconstruct (hq : q ≤ n) (hpos : 0 < q) (x : Fin n → K) :
    (∑ i : Fin q, embedLayer p q i.val (split p q n hq hpos x i).val) =
      ((degreeLTEquiv K n).symm x).val := by
  ext m
  by_cases hm : m < n
  · let j : Fin n := ⟨m,hm⟩
    exact (congrFun ((split p q n hq hpos).symm_apply_apply x) j).trans
      (congrFun ((degreeLTEquiv K n).apply_symm_apply x) j).symm
  rw [(degree_lt_iff_coeff_zero _ n).mp (mem_degreeLT.mp
    ((degreeLTEquiv K n).symm x).property) m (by omega)]
  let i : Fin q := ⟨m%q, Nat.mod_lt _ hpos⟩
  have hidx : m/q*q+i.val = m := decompose _ _
  have hlt : (n-1-i.val)/q+1 ≤ m/q := by
    rw [← not_lt, index_lt_iff hq hpos i, hidx]
    exact hm
  rw [← hidx, sum_embed_coeff hpos (fun a => (split p q n hq hpos x a).val) i]
  exact (degree_lt_iff_coeff_zero _ _).mp
    (mem_degreeLT.mp (split p q n hq hpos x i).property) _ hlt

/-- A filtration cutoff is equivalent to vanishing of the corresponding
upper layers of the coefficient array. -/
theorem below_iff (hq : q ≤ n) (hpos : 0 < q) (x : Fin n → K) (s : ℕ) :
    Below q s ((degreeLTEquiv K n).symm x).val ↔
      ∀ i : Fin q, s ≤ i.val → split p q n hq hpos x i = 0 := by
  rw [← split_reconstruct hq hpos x]
  let f := fun i : Fin q => (split p q n hq hpos x i).val
  constructor
  · intro h i hi
    apply Subtype.ext
    ext j
    change (f i).coeff j = (0 : K[X]).coeff j
    rw [coeff_zero, ← sum_embed_coeff hpos f i j]
    exact h _ (by rw [mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]; exact hi)
  · intro h m hm
    let i : Fin q := ⟨m%q, Nat.mod_lt _ hpos⟩
    have hidx : m/q*q+i.val = m := decompose _ _
    change (∑ a, embedLayer p q a.val (f a)).coeff m = 0
    rw [← hidx, sum_embed_coeff hpos f i]
    have hz : f i = 0 := congrArg Subtype.val (h i hm)
    rw [hz, coeff_zero]

end PaperLean.Residues
