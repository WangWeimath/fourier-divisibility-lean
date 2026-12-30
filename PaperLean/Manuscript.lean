module

public import PaperLean.CuspData

/-!
# Statements in the weight convention of the paper

The variable j may be any integer. The parameter J is j on
the integral branch and j+1/2 on the quadratic branch. The
real limit ensures that both the weight and the polynomial
degree are eventually in the classical range.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Manuscript

open Symbols Symbols.LevelIndex Filter Topology Appendix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


variable {ι : Type*} {l : Filter ι} {J : ι → ℤ} {ε : ℕ}

/-- The classical weight w+(p−1)(j+ε/2), expressed as an integer. -/
def weight (p : ℕ) (w : ℤ) (ε : ℕ) (j : ℤ) : ℤ :=
  w + (((p-1)/2 : ℕ) : ℤ)*(2*j+ε)

theorem weight_formula (hp3 : 3 ≤ p) (w : ℤ) (ε : ℕ) (j : ℤ)
    (E : Type*) [Field E] [CharZero E] :
    (↑(weight p w ε j) : E) = (w : E) + (p-1 : E)*((j : E)+(ε : E)/2) := by
  have ho := hp.out.eq_two_or_odd
  have h : (((p-1)/2 : ℕ) : E)*2+1 = (p : E) := by
    exact_mod_cast (show (p-1)/2*2+1=p by omega)
  simp only [weight,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  rw [← h]
  ring

variable (hr : Tendsto (fun i => (J i : ℝ)+(ε : ℝ)/2) l atTop)
variable (hq : Tendsto (fun i => (J i : ℚ_[p])+(ε : ℚ_[p])/2) l (𝓝 0))

include hr in
theorem eventually_nonnegative : ∀ᶠ i in l, 0 ≤ J i := by
  filter_upwards [hr.eventually (eventually_ge_atTop ((ε : ℝ)/2))] with i hi
  have he : (0 : ℝ) ≤ J i := by linarith
  exact_mod_cast he

include hr hq in
theorem approach : Approach p ε l (fun i => (J i).toNat) := by
  apply Approach.of_limits
  · apply hr.congr'
    filter_upwards [eventually_nonnegative hr] with i hi
    have hc := congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi)
    simp only [Int.cast_natCast] at hc
    rw [hc]
  · apply hq.congr'
    filter_upwards [eventually_nonnegative hr] with i hi
    have hc := congrArg (fun n : ℤ => (n : ℚ_[p])) (Int.toNat_of_nonneg hi)
    simp only [Int.cast_natCast] at hc
    rw [hc]

include hr hq in
theorem eventual_weight (hp5 : 5 ≤ p) (w : ℤ) :
    ∀ᶠ i in l, weight p w ε (J i) = (weightIndex p w ε (J i).toNat : ℤ) + 2 := by
  filter_upwards [eventually_nonnegative hr,(approach hr hq).weight_eq hp5 w] with i hi he
  rw [he,weight,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hi,Nat.cast_ofNat]

variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)
variable (hp5 : 5 ≤ p) (w : ℤ)
include hp5

/-- Appendix A. Both the weight and the cutoff are signed integers in
the statement. Their eventual lower bounds justify conversion to ℕ. -/
theorem lemma_local (hw : w ≤ 1)
    (hR : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hQ : Tendsto (fun i => (J i : Q)) l (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l, let k := weight p w 0 (J i)
      let n := (p : ℤ)^j + w - 1
      2 ≤ k ∧ 0 < n ∧ symbolHeight u ψ (k-2).toNat n.toNat =
        (d p L : ℝ)*n*(n+1)/2 - 2*(LevelIndex.rank L : ℝ)*n := by
  have ha : Approach p 0 l (fun i => (J i).toNat) :=
    approach (ε := 0) (by simpa using hR) (by simpa using hQ)
  have hk := eventual_weight (p := p) (J := J) (ε := 0) (l := l)
    (by simpa using hR) (by simpa using hQ) hp5 w
  have ht := Appendix.lemma_local u ψ hp5 w hw (J := fun i => (J i).toNat)
    (by simpa using ha.real_limit) (by simpa using ha.padic_limit)
  filter_upwards [ht,(tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually
    (eventually_ge_atTop (w.natAbs+2))] with j hj hpj
  filter_upwards [hj,hk] with i hi hi'
  have hn : 0 < (p : ℤ)^j + w - 1 := by
    rw [← Nat.cast_pow]
    omega
  dsimp only at hi ⊢
  rw [hi',add_sub_cancel_right,Int.toNat_natCast]
  refine ⟨by omega,hn,?_⟩
  unfold localCut at hi
  rw [Nat.cast_pow] at hi
  have hc := congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hn.le)
  simp only [Int.cast_natCast] at hc
  rw [hi,hc]

/-- Appendix B on partial symbols. No classical assumptions occur. -/
theorem quadratic_symbols
    (hR : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hQ : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, let k := weight p w 1 (J i)
        2 ≤ k ∧ |symbolHeight u ψ (k-2).toNat (S j) -
          (d p L : ℝ)*(S j : ℝ)^2/2| ≤ A * S j := by
  have ha : Approach p 1 l (fun i => (J i).toNat) :=
    approach (ε := 1) (by simpa using hR) (by simpa using hQ)
  have hk := eventual_weight (p := p) (J := J) (ε := 1) (l := l)
    (by simpa using hR) (by simpa using hQ) hp5 w
  obtain ⟨S,A,hS,hA,h⟩ := Appendix.quadratic_symbols u ψ hp5 w (J := fun i => (J i).toNat)
    (by simpa using ha.real_limit) (by simpa using ha.padic_limit)
  refine ⟨S,A,hS,hA,fun j => ?_⟩
  filter_upwards [h j,hk] with i hi hi'
  dsimp only
  rw [hi',add_sub_cancel_right,Int.toNat_natCast]
  exact ⟨by omega,hi⟩

variable {T : Tame p} {b : ℕ}

/-- Proposition quadratic for a cusp-form realization with the
classical trace, dimension and equivariance hypotheses. -/
theorem proposition_quadratic (hψ : ψ.IsQuadratic) (hd : CuspData u ψ T b)
    (he : Parity p ψ.toMonoidHom w 1)
    (hR : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hQ : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, let k := weight p w 1 (J i)
        2 ≤ k ∧ |T.height k.toNat (S j) - c p L * (S j : ℝ)^2| ≤ A * S j := by
  have ha : Approach p 1 l (fun i => (J i).toNat) :=
    approach (ε := 1) (by simpa using hR) (by simpa using hQ)
  have hk := eventual_weight (p := p) (J := J) (ε := 1) (l := l)
    (by simpa using hR) (by simpa using hQ) hp5 w
  obtain ⟨S,A,hS,hA,h⟩ := quadratic_of_cusp_data u ψ hp5 w hψ hd he
    (J := fun i => (J i).toNat) (by simpa using ha.real_limit) (by simpa using ha.padic_limit)
  refine ⟨S,A,hS,hA,fun j => ?_⟩
  filter_upwards [h j,hk] with i hi hi'
  dsimp only
  rw [hi']
  refine ⟨by omega,?_⟩
  rw [show (↑(weightIndex p w 1 (J i).toNat) + 2 : ℤ).toNat =
      weightIndex p w 1 (J i).toNat + 2 by omega]
  exact hi

end PaperLean.Manuscript
