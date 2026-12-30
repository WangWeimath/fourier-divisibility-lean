module

public import PaperLean.Level
public import PaperLean.SlashAction

/-!
# Free divisor bases and partial modular symbols

A free group-ring basis is expressed as an integral basis on the
product of the generator set and the projective congruence group.
This is the input from the freeness proposition in the main text.
Evaluation on the generators is a linear equivalence, proved here
for arbitrary commutative coefficient rings.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L κ : ℕ} {I : Type*} {R : Type*} [CommRing R]

/-- The orbit of a free family of divisors is a basis over the integers. -/
structure Frame (L : ℕ) (I : Type*) where
  base : I → Divisor
  orbit : Module.Basis (I × Level L) ℤ Divisor
  orbit_eq : ∀ i g, orbit (i,g) = translate (base i) g

/-- The Γ₀(Lp)-equivariant degree-zero partial modular symbols.
We use the sign-normalized group. The parity condition on the
character is needed for the action of both central signs to agree. -/
def space (χ : ZMod L →* R) (p κ : ℕ) : Submodule R (Divisor →ₗ[ℤ] Power R κ) where
  carrier := {f | ∀ (D : Divisor) (g : Level (L*p)),
    f (translate D g) = act χ g.mat (f D)}
  zero_mem' := by intro D g; simp
  add_mem' := by
    intro f h hf hh D g
    simp only [LinearMap.add_apply, hf D g, hh D g, map_add]
  smul_mem' := by
    intro c f hf D g
    simp only [LinearMap.smul_apply, hf D g, map_smul]

abbrev Symbol (χ : ZMod L →* R) (p κ : ℕ) := ↥(space χ p κ)

variable {χ : ZMod L →* R}

theorem equivariant (f : Symbol χ p κ) (D : Divisor) (g : Level (L*p)) :
    f.val (translate D g) = act χ g.mat (f.val D) := f.property D g

namespace Frame

variable (b : Frame (L*p) I)

/-- Extension from prescribed values by equivariance. -/
def extend (χ : ZMod L →* R) (x : I → Power R κ) : Divisor →ₗ[ℤ] Power R κ :=
  b.orbit.constr ℤ (fun i => act χ i.2.mat (x i.1))

theorem extend_orbit (χ : ZMod L →* R) (x : I → Power R κ) (i : I) (g : Level (L*p)) :
    b.extend χ x (b.orbit (i,g)) = act χ g.mat (x i) := by
  rw [extend, Module.Basis.constr_basis]

theorem extend_base (χ : ZMod L →* R) (x : I → Power R κ) (i : I) :
    b.extend χ x (b.base i) = x i := by
  have he := b.extend_orbit χ x i 1
  rwa [b.orbit_eq, translate_one, Level.one_mat, act_one] at he

theorem extend_mem (χ : ZMod L →* R) (x : I → Power R κ) :
    b.extend χ x ∈ space χ p κ := by
  intro D g
  have h : (b.extend χ x).comp (push g⁻¹.preserves) =
      ((act χ g.mat).restrictScalars ℤ).comp (b.extend χ x) := by
    apply b.orbit.ext
    rintro ⟨i,h⟩
    change b.extend χ x (translate (b.orbit (i,h)) g) =
      act χ g.mat (b.extend χ x (b.orbit (i,h)))
    rw [extend_orbit, b.orbit_eq, ← translate_mul, ← b.orbit_eq, extend_orbit, Level.mul_mat]
    exact act_mul χ _ _ ((Int.natCast_dvd_natCast.mpr (dvd_mul_right L p)).trans h.lower) _
  exact DFunLike.congr_fun h D

def evaluate (χ : ZMod L →* R) (κ : ℕ) : Symbol χ p κ ≃ₗ[R] (I → Power R κ) where
  toFun f i := f.val (b.base i)
  invFun x := ⟨b.extend χ x, b.extend_mem χ x⟩
  left_inv f := by
    apply Subtype.ext
    apply b.orbit.ext
    rintro ⟨i,g⟩
    change b.extend χ (fun i => f.val (b.base i)) (b.orbit (i,g)) = f.val (b.orbit (i,g))
    rw [extend_orbit, b.orbit_eq, equivariant]
  right_inv x := funext (b.extend_base χ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_apply (f : Symbol χ p κ) (i : I) :
    b.evaluate χ κ f i = f.val (b.base i) := rfl

/-- Coefficients in a different free basis are computed by an
integral linear combination of slash actions. -/
theorem expansion (f : Symbol χ p κ) (D : Divisor) :
    f.val D = ∑ i ∈ (b.orbit.repr D).support,
      (b.orbit.repr D i) • act χ i.2.mat (b.evaluate χ κ f i.1) := by
  have he := congrArg (fun d => f.val d) (b.orbit.linearCombination_repr D)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul] at he
  rw [← he]
  apply sum_congr rfl
  rintro ⟨i,g⟩ _
  rw [b.orbit_eq, equivariant, evaluate_apply]

end Frame

end PaperLean.Symbols
