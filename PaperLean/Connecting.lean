module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The connecting homomorphism of Appendix A.2

The residue map F is an explicit parameter. This lets two different integral
lifts have the very same kernel and quotient types, without quotient casts.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Connecting

open Matrix Module
variable {p : ℕ} [hp : Fact p.Prime] {I : Type*}
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

def red (x : I → R) : I → K := fun i => ρ (x i)

@[simp] theorem red_zero : red (0 : I → R) = 0 := by ext; simp [red]
@[simp] theorem red_add (x y : I → R) : red (x+y) = red x + red y := by
  ext; simp [red]
@[simp] theorem red_sub (x y : I → R) : red (x-y) = red x - red y := by
  ext; simp [red]
@[simp] theorem red_smul (a : R) (x : I → R) : red (a • x) = ρ a • red x := by
  ext; simp [red]
@[simp] theorem red_p (x : I → R) : red ((p : R) • x) = 0 := by
  rw [red_smul, map_natCast, ZMod.natCast_self, zero_smul]

theorem red_surjective (v : I → K) : ∃ x : I → R, red x = v := by
  exact ⟨fun i => ((v i).val : R), funext fun i => by simp [red]⟩

theorem zero_iff_dvd (a : R) : ρ a = 0 ↔ (p : R) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem unit_iff (a : R) : IsUnit a ↔ ρ a ≠ 0 := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]

theorem red_zero_iff (x : I → R) : red x = 0 ↔ ∃ y : I → R, x = (p : R) • y := by
  constructor
  · intro h
    have hh (i : I) : ∃ y, x i = (p : R) * y := (zero_iff_dvd _).mp (congrFun h i)
    choose y hy using hh
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact red_p y

variable [Fintype I] {A B : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

/-- The comparison between an integral matrix and its reduction. -/
def Presents (A : Matrix I I R) (F : (I → K) →ₗ[K] (I → K)) : Prop :=
  ∀ x, red (A *ᵥ x) = F (red x)

theorem presents_map (A : Matrix I I R) : Presents A (A.map ρ).mulVecLin :=
  fun x => funext (RingHom.map_mulVec ρ A x)

theorem red_mulVec (A : Matrix I I R) (x : I → R) :
    red (A *ᵥ x) = A.map ρ *ᵥ red x := presents_map A x

/-- A lift x and its divided output y, before passing to the cokernel. -/
theorem lift_exists (hA : Presents A F) (v : F.ker) :
    ∃ z : (I → R) × (I → R), red z.1 = v.val ∧ A *ᵥ z.1 = (p : R) • z.2 := by
  obtain ⟨x, hx⟩ := red_surjective v.val
  have hz : red (A *ᵥ x) = 0 := by rw [hA, hx]; exact v.property
  obtain ⟨y, hy⟩ := (red_zero_iff _).mp hz
  exact ⟨(x,y), hx, hy⟩

/-- Independence of the integral lift, including the actual quotient. -/
theorem lift_independent (hA : Presents A F) {x x' y y' : I → R}
    (hx : red x = red x') (hy : A *ᵥ x = (p : R) • y)
    (hy' : A *ᵥ x' = (p : R) • y') :
    F.range.mkQ (red y) = F.range.mkQ (red y') := by
  obtain ⟨w, hw⟩ := (red_zero_iff (x-x')).mp (by rw [red_sub, hx, sub_self])
  have he : y - y' = A *ᵥ w := by
    apply smul_right_injective (I → R) (show (p : R) ≠ 0 from NeZero.ne _)
    dsimp only
    rw [smul_sub, ← hy, ← hy', ← mulVec_sub, hw, mulVec_smul]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← red_sub, he, hA]
  exact ⟨red w, rfl⟩

def delta (hA : Presents A F) (v : F.ker) : (I → K) ⧸ F.range :=
  F.range.mkQ (red (lift_exists hA v).choose.2)

private theorem delta_eq (hA : Presents A F) {v : F.ker} {x y : I → R}
    (hx : red x = v.val) (hy : A *ᵥ x = (p : R) • y) :
    delta hA v = F.range.mkQ (red y) := by
  have h := (lift_exists hA v).choose_spec
  exact lift_independent hA (h.1.trans hx.symm) h.2 hy

/-- Equation local-connecting, as an F_p-linear map. -/
def boundary (hA : Presents A F) : F.ker →ₗ[K] ((I → K) ⧸ F.range) where
  toFun := delta hA
  map_add' v w := by
    obtain ⟨⟨x,y⟩, hx, hy⟩ := lift_exists hA v
    obtain ⟨⟨u,z⟩, hu, hz⟩ := lift_exists hA w
    change red x = v.val at hx
    change red u = w.val at hu
    change A *ᵥ x = (p : R) • y at hy
    change A *ᵥ u = (p : R) • z at hz
    rw [delta_eq hA hx hy, delta_eq hA hu hz, ← map_add, ← red_add]
    exact delta_eq hA (x := x+u) (by rw [red_add, hx, hu]; rfl)
      (by rw [mulVec_add, hy, hz, smul_add])
  map_smul' a v := by
    obtain ⟨⟨x,y⟩, hx, hy⟩ := lift_exists hA v
    change red x = v.val at hx
    change A *ᵥ x = (p : R) • y at hy
    obtain ⟨b, hb⟩ := ZMod.ringHom_surjective ρ a
    rw [delta_eq hA hx hy, RingHom.id_apply, ← map_smul, ← hb, ← red_smul]
    exact delta_eq hA (x := b • x) (by rw [red_smul, hx]; rfl)
      (by rw [mulVec_smul, hy, smul_comm])

theorem boundary_eq (hA : Presents A F) {v : F.ker} {x y : I → R}
    (hx : red x = v.val) (hy : A *ᵥ x = (p : R) • y) :
    boundary hA v = F.range.mkQ (red y) := delta_eq hA hx hy

/-- Changing entries modulo p² does not change the boundary map. -/
theorem boundary_congr (hA : Presents A F) (hB : Presents B F)
    (h : A.map (PadicInt.toZModPow 2) = B.map (PadicInt.toZModPow 2)) :
    boundary hA = boundary hB := by
  have hd (i j : I) : ∃ t, B i j - A i j = (p : R)^2 * t := by
    change (p : R)^2 ∣ B i j - A i j
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
    exact (congrArg (fun M => M i j) h).symm
  choose C hc using hd
  have hm : B = A + (p : R)^2 • Matrix.of C := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, ← hc]
    rw [add_sub_cancel]
  apply LinearMap.ext
  intro v
  obtain ⟨⟨x,y⟩, hx, hy⟩ := lift_exists hA v
  change red x = v.val at hx
  change A *ᵥ x = (p : R) • y at hy
  have hb : B *ᵥ x = (p : R) • (y + (p : R) • (Matrix.of C *ᵥ x)) := by
    rw [hm, add_mulVec, smul_mulVec, hy, pow_two, mul_smul, smul_add]
  rw [boundary_eq hA hx hy, boundary_eq hB hx hb, red_add, red_p, add_zero]

/-- A vector annihilated modulo p² already vanishes modulo p. -/
def Simple (A : Matrix I I R) : Prop :=
  ∀ x y, A *ᵥ x = (p : R) • y → red y = 0 → red x = 0

theorem injective_iff_simple (hA : Presents A F) :
    Function.Injective (boundary hA) ↔ Simple A := by
  constructor
  · intro hi x y hy hz
    have hx : red x ∈ F.ker := by
      rw [LinearMap.mem_ker, ← hA, hy, red_p]
    have he : boundary hA ⟨red x,hx⟩ = 0 := by
      rw [boundary_eq hA (x := x) (v := ⟨red x,hx⟩) rfl hy, hz, map_zero]
    exact congrArg Subtype.val (hi (he.trans (map_zero _).symm))
  · intro hs
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨⟨x,y⟩, hx, hy⟩ := lift_exists hA v
    change red x = v.val at hx
    change A *ᵥ x = (p : R) • y at hy
    rw [boundary_eq hA hx hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨w, hw⟩ := hv
    obtain ⟨z, hz⟩ := red_surjective w
    have h := hs (x - (p : R) • z) (y - A *ᵥ z)
      (by rw [mulVec_sub, hy, mulVec_smul, smul_sub])
      (by rw [red_sub, hA, hz, hw, sub_self])
    rw [red_sub, red_p, sub_zero, hx] at h
    exact Subtype.ext h

theorem bijective_iff_simple (hA : Presents A F) :
    Function.Bijective (boundary hA) ↔ Simple A := by
  have he : finrank K F.ker = finrank K ((I → K) ⧸ F.range) := by
    have h := F.finrank_range_add_finrank_ker
    have h' := F.range.finrank_quotient_add_finrank
    omega
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank he,
    and_self, injective_iff_simple hA]

end PaperLean.Connecting

