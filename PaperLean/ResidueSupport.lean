module

public import PaperLean.Filtration
public import PaperLean.Bases
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Support at the last low degree in Appendices A.4 and B.2

Write q = p^a and m = pq-t. For t ≥ 2 the last low degree m has
residue q-t, whereas the cutoff m+1 has residue q-t+1. We use the
strict bound q-t+1 on the residues of nonzero coefficients.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset Coordinates
variable {p : ℕ} [hp : Fact p.Prime] {a q s m n t : ℕ} {f g : (ZMod p)[X]}
local notation "K" => ZMod p

theorem Below.zero (p q s : ℕ) [Fact p.Prime] : Below q s (0 : (ZMod p)[X]) := by
  intro i _
  exact coeff_zero _

theorem Below.add (hf : Below q s f) (hg : Below q s g) : Below q s (f+g) := by
  intro i hi
  rw [coeff_add, hf i hi, hg i hi, zero_add]

theorem Below.sum {ι : Type*} (S : Finset ι) (w : ι → K[X])
    (hw : ∀ i ∈ S, Below q s (w i)) : Below q s (∑ i ∈ S, w i) := by
  intro i hi
  rw [finsetSum_coeff]
  exact sum_eq_zero fun j hj => hw j hj i hi

theorem Below.C_mul (hf : Below q s f) (u : K) : Below q s (C u*f) := by
  intro i hi
  rw [coeff_C_mul, hf i hi, mul_zero]

/-- Any multiplier in K[X^q] preserves the bound on residues. -/
theorem Below.mul_expand (hf : Below q s f) (hq : 0 < q) (W : K[X]) :
    Below q s (f * expand K q W) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨b,c⟩ hbc
  have he : b+c=i := mem_antidiagonal.mp hbc
  change f.coeff b * (expand K q W).coeff c = 0
  rw [coeff_expand hq]
  split
  · rename_i hc
    obtain ⟨d,hd⟩ := hc
    rw [← he, hd, Nat.add_mul_mod_self_left] at hi
    exact mul_eq_zero_of_left (hf b hi) _
  · exact mul_zero _

theorem expand_frobenius (a : ℕ) (W : K[X]) : expand K (p^a) W = W^(p^a) := by
  have h : iterateFrobenius K p a = RingHom.id K := by
    ext x
    rw [iterateFrobenius_def, ZMod.pow_card_pow, RingHom.id_apply]
  rw [← map_iterateFrobenius_expand p W a, h, Polynomial.map_id]

/-- A power of a linear polynomial is supported in residues at most the
residue of its exponent, by separating off the Frobenius powers. -/
theorem Below.linear_power (hg : g.natDegree ≤ 1) (hm : m % (p^a) < s) :
    Below (p^a) s (g^m) := by
  have hq : 0 < p^a := pow_pos hp.out.pos a
  have hl : Below (p^a) s (g^(m % (p^a))) := by
    intro i hi
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ hg).trans_lt
      (by rw [Nat.mul_one]; exact hm.trans_le (hi.trans (Nat.mod_le i _)))
  have he : g^m = g^(m % (p^a)) * expand K (p^a) (g^(m/(p^a))) := by
    rw [expand_frobenius, ← pow_mul, ← pow_add, Nat.mul_comm (m/(p^a)), Nat.mod_add_div]
  rw [he]
  exact hl.mul_expand hq _

/-- Translation and every other affine substitution preserve the filtration. -/
theorem Below.comp_linear (hf : Below (p^a) s f) (hg : g.natDegree ≤ 1) :
    Below (p^a) s (f.comp g) := by
  rw [f.as_sum_range_C_mul_X_pow, Polynomial.sum_comp]
  refine Below.sum _ _ fun i _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp]
  by_cases hi : s ≤ i % (p^a)
  · rw [hf i hi, map_zero, zero_mul]
    exact Below.zero _ _ _
  exact (Below.linear_power hg (lt_of_not_ge hi)).C_mul _

theorem Below.translate (hf : Below (p^a) s f) (c : K) :
    Below (p^a) s (f.comp (X-C c)) :=
  hf.comp_linear (natDegree_X_sub_C c).le

theorem Below.substitute (hf : Below (p^a) s f) (c : K) :
    Below (p^a) s (f.comp (C c-X)) :=
  hf.comp_linear ((natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le))

theorem Below.last_finite (a m : ℕ) (c : K) :
    Below (p^a) (m % (p^a)+1) ((C c-X)^m) :=
  Below.linear_power ((natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le))
    (Nat.lt_succ_self _)

/-- Reversing an exponent in the low range preserves its residue bound. -/
theorem residue_reverse (hq : 0 < q) {i : ℕ} (hi : i ≤ m) (h : m%q < i%q) :
    m%q < (m-i)%q := by
  have he : m%q = (i%q + (m-i)%q)%q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hi]
  have h₁ := Nat.mod_lt i hq
  have h₂ := Nat.mod_lt (m-i) hq
  by_cases hh : i%q + (m-i)%q < q
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hh), Nat.mod_eq_of_lt (by omega : i%q + (m-i)%q - q < q)] at he
  omega

theorem Below.reflect (hf : Below q (m%q+1) f) (hq : 0 < q) :
    Below q (m%q+1) (Polynomial.reflect m f) := by
  intro i hi
  rw [coeff_reflect]
  by_cases h : i ≤ m
  · rw [revAt_le h]
    exact hf _ (residue_reverse hq h hi)
  rw [revAt_eq_self_of_lt (lt_of_not_ge h)]
  exact hf _ hi

theorem Below.reverse (hq : 0 < q) {u : Fin n → K}
    (hu : Below q ((n-1)%q+1) (poly u)) :
    Below q ((n-1)%q+1) (poly (fun i => u i.rev)) := by
  intro i hi
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    rw [show i = j.val from rfl, poly_coeff, ← poly_coeff u j.rev]
    apply hu
    rw [Fin.val_rev, show n-(j.val+1) = n-1-i by change n-(i+1) = _; omega]
    exact residue_reverse hq (by omega) hi
  exact (degree_lt_iff_coeff_zero _ _).mp (poly_degree _) _ (by omega)

theorem Below.next_coeff (hf : Below q (m%q+1) f) (hm : m%q+1 < q) :
    f.coeff (m+1) = 0 := by
  apply hf
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hm]

/-- The residue bound can be checked on the original finite array. -/
theorem below_poly_iff {u : Fin n → K} :
    Below q s (poly u) ↔ ∀ i : Fin n, s ≤ i.val%q → u i = 0 := by
  constructor
  · intro h i hi
    rw [← poly_coeff u i]
    exact h _ hi
  · intro h i hi
    by_cases hn : i < n
    · exact (poly_coeff u ⟨i,hn⟩).trans (h ⟨i,hn⟩ hi)
    exact (degree_lt_iff_coeff_zero _ _).mp (poly_degree _) i (le_of_not_gt hn)

omit hp in
theorem last_residue (hp : 1 ≤ p) (ht : 2 ≤ t) (htq : t ≤ q) :
    (p*q-t)%q = q-t ∧ (p*q-t)%q+1 < q := by
  have he : (p-1)*q + q = p*q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hr : (p*q-t)%q = q-t := by
    rw [show p*q-t = (p-1)*q+(q-t) by omega, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hr, by omega⟩

variable {d r : ℕ}

open Local in
/-- On a vector supported in degree n-1, all target moments have
residues at most (n-1) mod q. This includes the reversed last row. -/
theorem last_moments (a : ℕ) (y : Index K r n → K)
    (hy : ∀ b (i : Fin n) z, i.val ≠ n-1 → y (b,i,z) = 0)
    (b : Fin r) (k : Fin (d+1)) :
    Below (p^a) ((n-1)%(p^a)+1)
      (poly (fun i => moments p d (target id r n y (b,i)) k)) := by
  have hy' (z : Option K) : Below (p^a) ((n-1)%(p^a)+1) (poly (fun i => y (b,i,z))) := by
    rw [below_poly_iff]
    intro i hi
    apply hy
    intro he
    rw [he] at hi
    omega
  have h₁ (c : K) : Below (p^a) ((n-1)%(p^a)+1)
      (poly (fun i => (target id r n y (b,i)).1 c)) := by
    change Below _ _ (poly (Coordinates.substitute c n (fun i => y (b,i,some c))))
    rw [substitute_poly]
    exact (hy' (some c)).substitute c
  have h₂ : Below (p^a) ((n-1)%(p^a)+1)
      (poly (fun i => (target id r n y (b,i)).2)) :=
    Below.reverse (pow_pos hp.out.pos a) (hy' none)
  rw [below_poly_iff]
  intro i hi
  have h₁' (c : K) := below_poly_iff.mp (h₁ c) i hi
  have h₂' := below_poly_iff.mp h₂ i hi
  simp [moments, h₁', h₂']

/-- The polynomial at a finite point of the source has the same support
bound as the kernel coordinates. -/
theorem kernel_support {I : Type*} {F : (I → K) →ₗ[K] (I → K)} (c : Chart F d r n)
    (hd₀ : 0 < d) (hd : d < p-1) (v : F.ker) (b : Fin r)
    (hv : ∀ j, Below q s (poly (fun i => c.kernel hd₀ hd v (b,i) j))) (z : K) :
    Below q s (poly (fun i => (c.source v.val (b,i)).1 z)) := by
  rw [below_poly_iff]
  intro i hi
  have he : c.kernel hd₀ hd v (b,i) = 0 :=
    funext fun j => below_poly_iff.mp (hv j) i hi
  rw [← c.kernel_spec hd₀ hd v (b,i), he, map_zero, map_zero]
  rfl

/-- After translation, multiplication by arbitrary shift polynomials in
X^q cannot produce a term of the cutoff degree. -/
theorem finite_shift_vanish {ι : Type*} (S : Finset ι) (u W : ι → K[X])
    (hu : ∀ i ∈ S, Below (p^a) (m%(p^a)+1) (u i))
    (hm : m%(p^a)+1 < p^a) (c : K) :
    ((∑ i ∈ S, expand K (p^a) (W i) * u i).comp (C c-X)).coeff (m+1) = 0 := by
  apply Below.next_coeff _ hm
  apply Below.substitute
  refine Below.sum _ _ fun i hi => ?_
  rw [mul_comm]
  exact (hu i hi).mul_expand (pow_pos hp.out.pos a) _

/-- The same bound works at infinity, with reversal in degree n-1
performed before applying any of the shifts. -/
theorem infinity_shift_vanish {ι : Type*} (S : Finset ι) (u : ι → Fin (m+1) → K)
    (W : ι → K[X]) (hu : ∀ i ∈ S, Below q (m%q+1) (poly (u i))) (hm : m%q+1 < q) :
    (∑ i ∈ S, expand K q (W i) * poly (fun j => u i j.rev)).coeff (m+1) = 0 := by
  apply Below.next_coeff _ hm
  refine Below.sum _ _ fun i hi => ?_
  rw [mul_comm]
  have hq : 0 < q := by omega
  exact (Below.reverse (n := m+1) (u := u i) hq (hu i hi)).mul_expand hq _

end PaperLean.Graded
