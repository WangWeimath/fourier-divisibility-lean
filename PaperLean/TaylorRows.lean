module

public import PaperLean.PointMatrix
public import PaperLean.Denominator
import Mathlib.Tactic.FieldSimp

/-!
# Reduction of the Taylor equations in A.2 and B.2

Use coefficient vectors of length n=m+1 for H and G. At each finite point
we translate to ξ=X-c before taking the reciprocal-power convolution. At
infinity we reverse the vectors. The twist multiplier on a finite difference
x is x^e, with e=0 or e=(p-1)/2. The equations are over the residue field.
-/

@[expose] public section
noncomputable section
namespace PaperLean.TaylorRows

open Polynomial Finset Local
variable {p : ℕ} [hp : Fact p.Prime] {n k d e : ℕ}
local notation "K" => ZMod p

/-- Translation on the n coefficients of a polynomial of degree less than n. -/
def shift (c : K) (n : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v i := (taylor c ((degreeLTEquiv K n).symm v).val).coeff i.val
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

theorem shift_injective (c : K) (n : ℕ) : Function.Injective (shift c n) := by
  intro v w h
  apply (degreeLTEquiv K n).symm.injective
  apply Subtype.ext
  apply taylor_injective c
  ext i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  have hz (u : degreeLT K n) : (taylor c u.val).coeff i = 0 := by
    apply (degree_lt_iff_coeff_zero _ n).mp _ i (le_of_not_gt hi)
    rw [degree_taylor]
    exact mem_degreeLT.mp u.property
  rw [hz, hz]

/-- The degree i coefficient of (1-xξ)^(-P) times the input vector. -/
def convolution (P : ℕ) (x : K) (v : Fin n → K) (i : Fin n) : K :=
  ∑ j ∈ range (i.val+1), (Denominator.binom P j : K) * x^j *
    v ⟨i.val-j, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem convolution_eq (hn : n ≤ p^k) (x : K) (v : Fin n → K) (i : Fin n) :
    convolution (p^k) x v i = v i := by
  rw [convolution, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [Denominator.binom]
  intro j hj hj0
  have hji := mem_range.mp hj
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr
    (Denominator.dvd_binom (Nat.pos_of_ne_zero hj0) (show j < p^k by omega))
  rw [hz, zero_mul, zero_mul]

/-- The constant term of the twisted reciprocal. Its value at 0 implements
the zero diagonal, even when e=0. -/
def weight (p k e : ℕ) (x : ZMod p) : ZMod p := x^e * (x^(p^k))⁻¹

theorem weight_eq (hd : 0 < d) (hexp : e+d = 1 ∨ e+d = p) (k : ℕ) (x : K) :
    weight p k e x = (x^d)⁻¹ := by
  rw [weight, ZMod.pow_card_pow]
  by_cases hx : x = 0
  · simp [hx, zero_pow hd.ne']
  have he : x^e * x^d = x := by
    rw [← pow_add]
    rcases hexp with h | h
    · rw [h, pow_one]
    · rw [h, ZMod.pow_card]
  field_simp
  exact he

/-- Equation tay in coordinates H,G, using all Taylor coefficients of
the denominator before proving that the positive ones vanish. -/
def rows (p k e : ℕ) [Fact p.Prime] (v y : Fin n → Points p) : Prop :=
  (∀ (c : ZMod p) (i : Fin n),
    shift c n (fun j => (y j).1 c) i =
      (∑ b : ZMod p, weight p k e (b-c) *
        convolution (p^k) (b-c)⁻¹ (shift c n (fun j => (v j).1 b)) i) +
        shift c n (fun j => (v j).2) i) ∧
  (∀ i : Fin n, (y i.rev).2 = weight p k e (-1) *
      ∑ b : ZMod p, convolution (p^k) b (fun j => (v j.rev).1 b) i)

private theorem translated_row (d : ℕ) (v : Fin n → Points p) (c : K) (i : Fin n) :
    shift c n (fun j => (point p d (v j)).1 c) i =
      (∑ b : K, ((b-c)^d)⁻¹ * shift c n (fun j => (v j).1 b) i) +
        shift c n (fun j => (v j).2) i := by
  have hv : (fun j => (point p d (v j)).1 c) =
      (∑ b : K, ((b-c)^d)⁻¹ • (fun j => (v j).1 b)) + (fun j => (v j).2) := by
    funext j
    simp only [point, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hv, map_add, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The two systems have exactly the same graph for m<P. -/
theorem rows_iff (hn : n ≤ p^k) (hd : 0 < d) (hexp : e+d = 1 ∨ e+d = p)
    (v y : Fin n → Points p) :
    rows p k e v y ↔ ∀ i, y i = point p d (v i) := by
  unfold rows
  simp_rw [convolution_eq hn, weight_eq hd hexp, ← translated_row,
    ← inv_pow, inv_neg, inv_one]
  constructor
  · rintro ⟨hf, hi⟩ i
    apply Prod.ext
    · funext c
      exact congrFun (shift_injective c n (funext (hf c))) i
    · simpa only [Fin.rev_rev] using! hi i.rev
  · intro h
    have hy : y = fun i => point p d (v i) := funext h
    rw [hy]
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem untwisted_kernel (hp5 : 5 ≤ p) (hn : n ≤ p^k) (v : Fin n → Points p) :
    rows p k 0 v 0 ↔ ∃ f g : Fin n → K, ∀ i,
      (∀ b, (v i).1 b = f i + b * g i) ∧ (v i).2 = g i := by
  rw [rows_iff hn (d := 1) (by decide) (Or.inl rfl)]
  constructor
  · intro h
    have hh := fun i => (affine_kernel hp5 (v i)).mp (h i).symm
    choose f g hfg using hh
    exact ⟨f, g, hfg⟩
  · rintro ⟨f, g, h⟩ i
    exact ((affine_kernel hp5 (v i)).mpr ⟨f i, g i, h i⟩).symm

theorem twisted_rows (hp5 : 5 ≤ p) (hn : n ≤ p^k) (v y : Fin n → Points p) :
    rows p k ((p-1)/2) v y ↔ ∀ i, y i = point p ((p+1)/2) (v i) := by
  have hodd := hp.out.eq_two_or_odd
  exact rows_iff hn (by omega) (Or.inr (by omega)) v y

/-- Solvability of the truncated Taylor equations is equivalent to vanishing
of all moments in the paper, coefficient by coefficient. -/
theorem image_iff (hn : n ≤ p^k) (hd : 0 < d) (hd' : d < p-1)
    (hexp : e+d = 1 ∨ e+d = p) (y : Fin n → Points p) :
    (∃ v, rows p k e v y) ↔ ∀ i, moments p d (y i) = 0 := by
  constructor
  · rintro ⟨v, hv⟩ i
    rw [(rows_iff hn hd hexp v y).mp hv i]
    exact moments_point hd hd' _
  · intro h
    have hi (i : Fin n) : ∃ x, point p d x = y i := by
      rw [← LinearMap.mem_range, range_point hd hd']
      exact h i
    choose v hv using hi
    exact ⟨v, (rows_iff hn hd hexp v y).mpr (fun i => (hv i).symm)⟩

/-- The twisted kernel in equation coordinates. Its i-th column of parameters
is a polynomial in the finite point b of degree at most (p+1)/2. -/
theorem twisted_kernel (hp5 : 5 ≤ p) (hn : n ≤ p^k) (v : Fin n → Points p) :
    rows p k ((p-1)/2) v 0 ↔
      ∃ F : Fin n → degreeLT K ((p+1)/2+1), ∀ i, param p ((p+1)/2) (F i) = v i := by
  rw [twisted_rows hp5 hn]
  have hk := ker_point (p := p) (d := (p+1)/2) (by omega) (by omega)
  constructor
  · intro h
    have hi (i : Fin n) : ∃ f, param p ((p+1)/2) f = v i := by
      rw [← LinearMap.mem_range, ← hk]
      exact (h i).symm
    exact Classical.skolem.mp hi
  · rintro ⟨F, hf⟩ i
    have hm : v i ∈ LinearMap.ker (point p ((p+1)/2)) := by
      rw [hk]
      exact ⟨F i, hf i⟩
    exact (LinearMap.mem_ker.mp hm).symm

end PaperLean.TaylorRows

