module

public import PaperLean.FivePowers
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Polynomial components of the exceptional system at five

Writing Z = X^Q splits the coefficient module into Q copies of S[Z],
where S = ℤ/625ℤ. The decomposition commutes with division and remainder
by every monic polynomial in Z. The identities for the two denominators
then reduce the long truncation to components of length 250 or 249.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five

open Polynomial Finset
local notation "S" => ZMod 625
local instance : Fact (1 < 625) := ⟨by decide⟩
variable {Q a t : ℕ}

/-- Insert one polynomial in the residue class i of the exponent. -/
def embed (Q i : ℕ) : S[X] →ₗ[S] S[X] where
  toFun f := X^i * expand S Q f
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp

/-- Extract the coefficients in degrees jQ+i, in increasing order of j. -/
def component (i : Fin Q) : S[X] →ₗ[S] S[X] where
  toFun f := contract Q (f /ₘ X^i.val)
  map_add' f g := by rw [add_divByMonic, contract_add (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))]
  map_smul' s f := by
    have hQ : Q ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    rw [← divByMonicHom_apply, map_smul, divByMonicHom_apply]
    ext j
    rw [RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul, coeff_contract hQ, coeff_C_mul,
      coeff_C_mul, coeff_contract hQ]

theorem component_coeff (i : Fin Q) (f : S[X]) (j : ℕ) :
    (component i f).coeff j = f.coeff (j*Q+i.val) := by
  change (contract Q (f /ₘ X^i.val)).coeff j = _
  rw [coeff_contract (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))]
  have hd := degree_modByMonic_lt f (monic_X_pow i.val)
  rw [degree_X_pow] at hd
  conv_rhs => rw [← modByMonic_add_div f (X^i.val)]
  rw [coeff_add, coeff_X_pow_mul, (degree_lt_iff_coeff_zero _ _).mp hd _ (by omega),
    zero_add]

private theorem embed_off (i : Fin Q) (f : S[X]) (m : ℕ) (hm : m % Q ≠ i.val) :
    (embed Q i.val f).coeff m = 0 := by
  change (X^i.val * expand S Q f).coeff m = 0
  rw [coeff_X_pow_mul']
  split
  · rename_i h
    rw [coeff_expand (Nat.zero_lt_of_lt i.isLt), ite_eq_right]
    rintro ⟨b,hb⟩
    apply hm
    rw [show m = Q*b+i.val by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  · rfl

theorem component_sum (g : Fin Q → S[X]) (i : Fin Q) :
    component i (∑ r : Fin Q, embed Q r.val (g r)) = g i := by
  ext j
  rw [component_coeff, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
  · change (X^i.val * expand S Q (g i)).coeff (j*Q+i.val) = _
    rw [coeff_X_pow_mul, coeff_expand_mul (Nat.zero_lt_of_lt i.isLt)]
  · intro r _ hr
    apply embed_off
    rw [mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    exact fun he => hr (Fin.ext he.symm)

theorem sum_component (hQ : 0 < Q) (f : S[X]) :
    (∑ r : Fin Q, embed Q r.val (component r f)) = f := by
  ext m
  let i : Fin Q := ⟨m % Q, Nat.mod_lt m hQ⟩
  have he : m / Q * Q + i.val = m := by
    change m / Q * Q + m % Q = m
    rw [mul_comm, Nat.div_add_mod]
  rw [← he, ← component_coeff, component_sum, component_coeff]

/-- Coefficient coordinates for all Q residue classes, without a degree cutoff. -/
def components (hQ : 0 < Q) : S[X] ≃ₗ[S] (Fin Q → S[X]) where
  toFun f i := component i f
  invFun g := ∑ r : Fin Q, embed Q r.val (g r)
  left_inv := sum_component hQ
  right_inv g := funext (component_sum g)
  map_add' f g := funext fun i => map_add (component i) f g
  map_smul' s f := funext fun i => map_smul (component i) s f

theorem component_mul_expand (i : Fin Q) (f g : S[X]) :
    component i (f * expand S Q g) = component i f * g := by
  have he : f * expand S Q g = ∑ r : Fin Q, embed Q r.val (component r f * g) := by
    conv_lhs => rw [← sum_component (Nat.zero_lt_of_lt i.isLt) f, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    change X^r.val * expand S Q (component r f) * expand S Q g =
      X^r.val * expand S Q (component r f * g)
    rw [map_mul, mul_assoc]
  rw [he, component_sum]

/-- Monic division in Z commutes with extraction of coefficients in each class. -/
theorem component_div_mod (i : Fin Q) (f : S[X]) {g : S[X]} (hg : g.Monic) :
    component i (f /ₘ expand S Q g) = component i f /ₘ g ∧
    component i (f %ₘ expand S Q g) = component i f %ₘ g := by
  have hm : (expand S Q g).Monic := (monic_expand_iff (Nat.zero_lt_of_lt i.isLt)).mpr hg
  have hd := degree_modByMonic_lt f hm
  rw [degree_eq_natDegree hm.ne_zero, natDegree_expand] at hd
  have h := div_modByMonic_unique (f := component i f)
    (component i (f /ₘ expand S Q g)) (component i (f %ₘ expand S Q g)) hg
  refine And.imp Eq.symm Eq.symm (h ⟨?_, ?_⟩)
  · rw [mul_comm g, ← component_mul_expand, mul_comm _ (expand S Q g), ← map_add,
      modByMonic_add_div]
  · rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro j hj
    rw [component_coeff]
    exact (degree_lt_iff_coeff_zero _ _).mp hd _ ((Nat.mul_le_mul_right Q hj).trans
      (Nat.le_add_right _ _))

/-- The full finite Taylor modulus, in the monic sign convention. -/
theorem expand_modulus {c : S} (hc : c^5 = c) (a : ℕ) :
    expand S (5^a) ((X-C c)^250) = (X-C c)^(250*5^a) := by
  have he := (component_denominators hc X a).1
  rw [← neg_sub X (C c), ← neg_sub (X^(5^a)) (C c),
    (show Even (250*5^a) from Even.mul_right (by decide) _).neg_pow,
    (show Even 250 from by decide).neg_pow] at he
  rw [map_pow, map_sub, expand_X, expand_C, he]

theorem finite_reduction {c : S} (hc : c^5 = c) (i : Fin (5^a)) (f : S[X]) :
    component i (f %ₘ (X-C c)^(250*5^a)) = component i f %ₘ (X-C c)^250 := by
  rw [← expand_modulus hc a]
  exact (component_div_mod i f ((monic_X_sub_C c).pow 250)).2

theorem infinity_part (i : Fin Q) (f : S[X]) (m : ℕ) :
    component i (f /ₘ X^(m*Q)) = component i f /ₘ X^m := by
  have he := (component_div_mod i f (monic_X_pow m)).1
  rwa [map_pow, expand_X, ← pow_mul, Nat.mul_comm Q] at he

/-- The last component is shorter precisely for t = 2. -/
def componentLength (t : ℕ) (i : Fin Q) : ℕ :=
  if t = 2 ∧ i.val + 1 = Q then 249 else 250

theorem component_index (ht : t = 1 ∨ t = 2) (i : Fin Q) (j : ℕ) :
    j*Q+i.val < 250*Q-t+1 ↔ j < componentLength t i := by
  rcases lt_trichotomy j 249 with h | rfl | h
  · have he := Nat.mul_le_mul_right Q (show j+1 ≤ 249 by omega)
    rw [Nat.add_mul, one_mul] at he
    unfold componentLength
    split <;> omega
  · unfold componentLength
    split <;> omega
  · have he := Nat.mul_le_mul_right Q (show 250 ≤ j by omega)
    unfold componentLength
    split <;> omega

theorem degree_iff_components (ht : t = 1 ∨ t = 2) (hQ : 0 < Q) (f : S[X]) :
    f.degree < (↑(250*Q-t+1) : WithBot ℕ) ↔
      ∀ i : Fin Q, (component i f).degree < componentLength t i := by
  simp only [degree_lt_iff_coeff_zero, component_coeff]
  constructor
  · intro hf i j hj
    exact hf _ (not_lt.mp (mt (component_index ht i j).mp (not_lt.mpr hj)))
  · intro h m hm
    let i : Fin Q := ⟨m % Q, Nat.mod_lt m hQ⟩
    have he : m / Q * Q + i.val = m := by
      change m / Q * Q + m % Q = m
      rw [mul_comm, Nat.div_add_mod]
    rw [← he]
    apply h
    rw [← not_lt, ← component_index ht, he]
    exact not_lt.mpr hm

/-- The numerator used to put the extra column over the common
denominator b - Z. -/
def extraNumerator (Q : ℕ) (b : S) : S[X] :=
  ∑ i : Fin Q, embed Q i.val (C (b^(Q-1-i.val)))

theorem extra_component (i : Fin Q) (b : S) :
    component i (extraNumerator Q b) = C (b^(Q-1-i.val)) :=
  component_sum (fun r : Fin Q => C (b^(Q-1-r.val))) i

theorem extra_geometric {b : S} (hb : b^5 = b) (a : ℕ) :
    (C b-X) * extraNumerator (5^a) b = C b-X^(5^a) := by
  have hb' : (C b : S[X])^5 = C b := by rw [← map_pow, hb]
  rw [extraNumerator, Fin.sum_univ_eq_sum_range
    (fun i => embed (5^a) i (C (b^(5^a-1-i)))), ← geometric hb' X a]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change X^i * expand S (5^a) (C (b^(5^a-1-i))) = _
  rw [expand_C, map_pow, mul_comm]

/-- The two choices of degree of the extra column at infinity. -/
theorem extra_infinity (hQ : 0 < Q) :
    (X : S[X])^(250*Q) = embed Q 0 (X^250) ∧
    (X : S[X])^(250*Q-1) = embed Q (Q-1) (X^249) := by
  constructor
  · change X^(250*Q) = (X : S[X])^0 * expand S Q (X^250)
    rw [map_pow, expand_X, ← pow_mul, pow_zero, one_mul, Nat.mul_comm]
  · change X^(250*Q-1) = (X : S[X])^(Q-1) * expand S Q (X^249)
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, Nat.mul_comm Q]
    congr 1
    omega

/-- The completion term is the geometric numerator times a polynomial
in Z. Cancellation is valid since X - c is monic, even over S. -/
theorem completion {c : S} (hc : c^5 = c) (a : ℕ) :
    (C c-X)^(250*5^a-1) =
      extraNumerator (5^a) c * expand S (5^a) ((C c-X)^249) := by
  have hQ : 0 < (5 : ℕ)^a := by positivity
  apply (monic_X_sub_C c).isRegular.left
  dsimp only
  rw [← neg_sub (C c) X, neg_mul, neg_mul, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ 250*5^a), (component_denominators hc X a).1,
    ← mul_assoc, extra_geometric hc, map_pow, map_sub, expand_C, expand_X, ← pow_succ']

theorem completion_component {c : S} (hc : c^5 = c) (i : Fin (5^a)) :
    component i ((C c-X)^(250*5^a-1)) = C (c^(5^a-1-i.val)) * (C c-X)^249 := by
  rw [completion hc a, component_mul_expand, extra_component]

/-- The final component receives exactly its first omitted term. -/
theorem completion_top {c : S} (hc : c^5 = c) (i : Fin (5^a)) (hi : i.val + 1 = 5^a)
    (z : S) :
    component i (C z * (C c-X)^(250*5^a-1)) = C z * (C c-X)^249 := by
  rw [← smul_eq_C_mul, map_smul, completion_component hc,
    show 5^a-1-i.val = 0 by omega, pow_zero, map_one, one_mul, smul_eq_C_mul]

/-- For terminal data the common factor in Z survives in every component. -/
theorem terminal_component {c : S} (hc : c^5 = c) (ha : 4 ≤ a)
    (i : Fin (5^a)) {f : S[X]} (hf : (X-C c)^(250*5^a-5) ∣ f) :
    (X-C c)^249 ∣ component i f := by
  obtain ⟨g, hg⟩ := dvd_trans (terminal_powers hc ha).2 hf
  have he : (X^(5^a)-C c)^249 = expand S (5^a) ((X-C c)^249) := by
    rw [map_pow, map_sub, expand_X, expand_C]
  rw [hg, he, mul_comm, component_mul_expand]
  exact dvd_mul_left _ _

/-- A retained component of length 249 cannot contain terminal data. -/
theorem terminal_short_zero {c : S} (hc : c^5 = c) (ha : 4 ≤ a)
    (i : Fin (5^a)) (hi : i.val + 1 = 5^a) {f : S[X]}
    (hd : f.degree < (↑(250*5^a-2+1 : ℕ) : WithBot ℕ)) (hf : (X-C c)^(250*5^a-5) ∣ f) :
    component i f = 0 := by
  have hi' := (degree_iff_components (t := 2) (Or.inr rfl)
    (show 0 < (5 : ℕ)^a by positivity) f).mp hd i
  simp only [componentLength, hi, and_self, ite_true] at hi'
  have hm := (monic_X_sub_C c).pow 249
  have hr : component i f %ₘ (X-C c)^249 = component i f := by
    rw [modByMonic_eq_self_iff hm, degree_eq_natDegree hm.ne_zero, (monic_X_sub_C c).natDegree_pow,
      natDegree_X_sub_C]
    simpa using hi'
  rw [← hr, (modByMonic_eq_zero_iff_dvd hm).mpr (terminal_component hc ha i hf)]

/-- Only the last Taylor coefficient of a full component can survive
when the prescribed finite polynomial is supported in the terminal degrees. -/
theorem terminal_full {c : S} (hc : c^5 = c) (ha : 4 ≤ a)
    (i : Fin (5^a)) {f : S[X]} (hd : (component i f).degree < (↑(250 : ℕ) : WithBot ℕ))
    (hf : (X-C c)^(250*5^a-5) ∣ f) :
    ∃ z : S, component i f = C z * (X-C c)^249 := by
  obtain ⟨g, hg⟩ := terminal_component hc ha i hf
  rw [hg, mul_comm]
  by_cases hz : g = 0
  · exact ⟨0, by rw [map_zero, hz]⟩
  have hm := (monic_X_sub_C c).pow 249
  have hn : (X-C c)^249 * g ≠ 0 := by
    intro he
    apply hz
    apply hm.isRegular.left
    exact he.trans (mul_zero _).symm
  rw [hg, ← natDegree_lt_iff_degree_lt hn, hm.natDegree_mul' hz,
    (monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one] at hd
  exact ⟨g.coeff 0, congrArg (fun z => z * (X-C c)^249)
    (eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega))⟩

/-- The first five omitted rows at infinity read the coefficient of Z⁻¹
in the last five components after the denominator Z^250 is restored. -/
theorem infinity_omitted (f : S[X]) (hQ : 5 ≤ Q) {r : ℕ} (hr : r < 5) :
    f.coeff (250*Q-1-r) =
      (component (⟨Q-1-r, by omega⟩ : Fin Q) f).coeff 249 := by
  rw [component_coeff]
  congr 1
  dsimp
  omega

/-- Modulo (X-c)^5 each coefficient polynomial in Z can be replaced
by its value at c. -/
theorem freeze_components {c : S} (hc : c^5 = c) (ha : 4 ≤ a) (f : S[X]) :
    (X-C c)^5 ∣ f - ∑ i : Fin (5^a), X^i.val * C ((component i f).eval c) := by
  conv_rhs => lhs; rw [← sum_component (show 0 < (5 : ℕ)^a by positivity) f]
  rw [← sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  change (X-C c)^5 ∣ X^i.val * expand S (5^a) (component i f) -
    X^i.val * C ((component i f).eval c)
  rw [← mul_sub, ← expand_C (R := S) (p := 5^a) ((component i f).eval c), ← map_sub]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (terminal_powers hc ha).1
  have hdiv : X-C c ∣ component i f - C ((component i f).eval c) := X_sub_C_dvd_sub_C_eval
  simpa only [map_sub, expand_X, expand_C] using map_dvd (expand S (5^a)) hdiv

/-- The five omitted finite coefficients depend only on the remainder and
the first omitted coefficient of each full component. -/
theorem finite_omitted {c : S} (hc : c^5 = c) (ha : 4 ≤ a) (f : S[X]) :
    (X-C c)^(250*5^a+5) ∣ f - (f %ₘ (X-C c)^(250*5^a) +
      (X-C c)^(250*5^a) * ∑ i : Fin (5^a),
        X^i.val * C ((component i f /ₘ (X-C c)^250).eval c)) := by
  have h := freeze_components hc ha (f /ₘ (X-C c)^(250*5^a))
  have he (i : Fin (5^a)) :
      component i (f /ₘ (X-C c)^(250*5^a)) = component i f /ₘ (X-C c)^250 := by
    rw [← expand_modulus hc a]
    exact (component_div_mod i f ((monic_X_sub_C c).pow 250)).1
  simp only [he] at h
  conv_rhs => lhs; rw [← modByMonic_add_div f ((X-C c)^(250*5^a))]
  rw [add_sub_add_left_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ h

end PaperLean.Five
