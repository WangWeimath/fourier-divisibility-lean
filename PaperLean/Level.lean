module

public import PaperLean.EvenCusps
public import PaperLean.CosetLevel

/-!
# Sign-normalized congruence groups

For 4 dividing the level, each class modulo the central signs has
exactly one representative whose diagonal entries are 1 modulo 4.
This realizes the projective congruence group by integral matrices
and gives its right action on degree-zero divisors.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {L M : ℕ}

@[ext]
structure Level (L : ℕ) where
  mat : IntMat2
  four : GammaOne 4 mat
  lower : (L : ℤ) ∣ mat 1 0

namespace Level

theorem det (g : Level L) : g.mat.det = 1 := g.four.det

def ofGammaOne (h : 4 ∣ L) {A : IntMat2} (ha : GammaOne L A) : Level L :=
  ⟨A,⟨ha.det, (Int.natCast_dvd_natCast.mpr h).trans ha.top,
    (Int.natCast_dvd_natCast.mpr h).trans ha.lower,
    (Int.natCast_dvd_natCast.mpr h).trans ha.bottom⟩, ha.lower⟩

instance : One (Level L) := ⟨⟨1, GammaOne.one _, by simp⟩⟩
instance : Mul (Level L) := ⟨fun g h => ⟨g.mat*h.mat,g.four.mul h.four,by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (g.lower.mul_right _) (h.lower.mul_left _)⟩⟩

instance : Inv (Level L) := ⟨fun g => ⟨g.mat.adjugate,by
  refine ⟨?_,?_,?_,?_⟩
  · rw [det_adjugate, g.det, one_pow]
  · rw [adjugate_fin_two]
    exact g.four.bottom
  · rw [adjugate_fin_two]
    exact dvd_neg.mpr g.four.lower
  · rw [adjugate_fin_two]
    exact g.four.top, by
  rw [adjugate_fin_two]
  exact dvd_neg.mpr g.lower⟩⟩

@[simp] theorem one_mat : (1 : Level L).mat = 1 := rfl
@[simp] theorem mul_mat (g h : Level L) : (g*h).mat = g.mat*h.mat := rfl
theorem inv_mat (g : Level L) : g⁻¹.mat = g.mat.adjugate := rfl

instance : Group (Level L) where
  mul_assoc g h j := Level.ext (Matrix.mul_assoc g.mat h.mat j.mat)
  one_mul g := Level.ext (Matrix.one_mul _)
  mul_one g := Level.ext (Matrix.mul_one _)
  inv_mul_cancel g := Level.ext (by
    rw [mul_mat,inv_mat,adjugate_mul,g.det,one_smul,one_mat])

theorem inv_mul_mat (g : Level L) : g⁻¹.mat * g.mat = 1 := by
  rw [← mul_mat, inv_mul_cancel, one_mat]

theorem mul_inv_mat (g : Level L) : g.mat * g⁻¹.mat = 1 := by
  rw [← mul_mat, mul_inv_cancel, one_mat]

theorem preserves (g : Level L) : Preserves g.mat := by
  obtain ⟨a,ha⟩ := g.four.top
  obtain ⟨c,hc⟩ := g.four.lower
  have htop : g.mat 0 0 = (4 : ℤ)*a+1 := by omega
  constructor
  · rw [htop]
    norm_num
    exact Or.inl (by decide)
  · rw [hc]
    norm_num
    exact Or.inl (by decide)

/-- The subgroup inclusion does not change the integer matrix. -/
def down (h : L ∣ M) (g : Level M) : Level L :=
  ⟨g.mat,g.four,(Int.natCast_dvd_natCast.mpr h).trans g.lower⟩

def forget {p : ℕ} (g : Level (L*p)) : Level L := down (dvd_mul_right _ _) g

theorem forget_injective {p : ℕ} : Function.Injective (forget (L := L) (p := p)) :=
  fun _ _ h => Level.ext (congrArg (fun x : Level L => x.mat) h)

def upgrade {p : ℕ} (h : Nat.Coprime L p) (g : Level L)
    (hc : (p : ℤ) ∣ g.mat 1 0) : Level (L*p) :=
  ⟨g.mat,g.four,by rw [Nat.cast_mul]; exact h.isCoprime.mul_dvd g.lower hc⟩

theorem exists_sign (hL : 4 ∣ L) {A : IntMat2} (hd : A.det = 1) (hc : (L : ℤ) ∣ A 1 0) :
    ∃ g : Level L, A = g.mat ∨ A = -g.mat := by
  have h₄ : (4 : ℤ) ∣ A 1 0 := (Int.natCast_dvd_natCast.mpr hL).trans hc
  have he : (A 0 0 : ZMod 4)*(A 1 1 : ZMod 4) = 1 := by
    rw [det_fin_two] at hd
    have hz : (A 1 0 : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₄
    have e := congrArg (Int.castRingHom (ZMod 4)) hd
    simpa [hz] using e
  have hs : ∀ a d : ZMod 4, a*d=1 → (a=1 ∧ d=1) ∨ (a= -1 ∧ d= -1) := by decide
  rcases hs _ _ he with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨⟨A, ⟨hd,?_,h₄,?_⟩,hc⟩, Or.inl rfl⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ha]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hb]
  · refine ⟨⟨-A, ⟨?_,?_,dvd_neg.mpr h₄,?_⟩,dvd_neg.mpr hc⟩, Or.inr (neg_neg A).symm⟩
    · rw [det_neg, Fintype.card_fin, hd]; norm_num
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ha]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hb]

theorem sign_unique (g h : Level L) (he : g.mat = h.mat ∨ g.mat = -h.mat) : g=h := by
  rcases he with he|he
  · exact Level.ext he
  · have h₁ := g.four.top
    have h₂ := h.four.top
    rw [he, Matrix.neg_apply] at h₁
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    omega

end Level

def translate (D : Divisor) (g : Level L) : Divisor := push (g⁻¹.preserves) D

@[simp] theorem translate_one (D : Divisor) : translate D (1 : Level L) = D := by
  unfold translate
  simp only [inv_one]
  exact push_one D

theorem translate_mul (D : Divisor) (g h : Level L) :
    translate D (g*h) = translate (translate D g) h := by
  unfold translate
  rw [← push_mul]
  apply push_congr
  rw [_root_.mul_inv_rev, Level.mul_mat]

end PaperLean.Symbols
