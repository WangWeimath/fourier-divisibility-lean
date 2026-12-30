module

public import PaperLean.Representatives

/-!
# Reindexing the sum in equation values

The action of the representative at c sends the affine line bijectively
onto the complement of c. The change between the two representatives of
the resulting point fixes infinity modulo p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Finset Matrix
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Image of a finite point u under the representative at c. -/
def point : Option K → K → Option K
  | none, u => some u
  | some c, u => if u = 0 then none else some (c-u⁻¹)

theorem point_ne (c : Option K) (u : K) : point c u ≠ c := by
  cases c with
  | none => simp [point]
  | some c => by_cases h : u = 0 <;> simp [point, h]

theorem point_injective (c : Option K) : Function.Injective (point c) := by
  intro u v h
  cases c with
  | none => exact Option.some.inj h
  | some c =>
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp_all [point]

/-- The sum over the affine parameter visits each point other than c once. -/
theorem point_sum {M : Type*} [AddCommMonoid M] (c : Option K) (f : Option K → M) :
    ∑ u : K, f (point c u) = ∑ b : Option K, if b = c then 0 else f b := by
  have he : (∑ b : Option K, if b = c then 0 else f b) =
      ∑ b ∈ univ.filter (fun b => b ≠ c), f b := by rw [sum_filter]; simp
  rw [he]
  refine sum_bij (fun u _ => point c u) (fun u _ => mem_filter.mpr
    ⟨mem_univ _, point_ne c u⟩) (fun _ _ _ _ h => point_injective c h) ?_ (fun _ _ => rfl)
  intro b hb
  have h := (mem_filter.mp hb).2
  cases c with
  | none =>
    cases b with
    | none => exact (h rfl).elim
    | some b => exact ⟨b,mem_univ _,rfl⟩
  | some c =>
    cases b with
    | none => exact ⟨0,mem_univ _,by simp [point]⟩
    | some b =>
      have hn : c-b ≠ 0 := sub_ne_zero.mpr fun e => h (congrArg some e.symm)
      exact ⟨(c-b)⁻¹,mem_univ _,by simp [point, hn]⟩

variable {s : ℕ} {v : ZMod p → ℤ_[p]} {g ginv : Option (ZMod p) → Mat2 p}
local notation "ρₛ" => (PadicInt.toZModPow (p := p) s)

private theorem reduce_residue (hs : 1 ≤ s) (x : R) :
    ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) K (ρₛ x) = ρ x := by
  have hd : ρₛ (x - ((ρₛ x).val : R)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hd
  have he := (Connecting.zero_iff_dvd _).mpr ((dvd_pow_self _ (by omega : s ≠ 0)).trans hd)
  rw [map_sub, map_natCast, sub_eq_zero] at he
  rw [he, ← ZMod.natCast_zmod_val (ρₛ x), map_natCast, ZMod.natCast_zmod_val]

/-- The lower left entry vanishes modulo p, as required for the
stabilizer of infinity in the change of representatives. -/
theorem RepresentativesAt.stabilizer (hg : RepresentativesAt s v g ginv) (hs : 1 ≤ s)
    (hv : ∀ b, ρ (v b) = b) (c : Option K) (u : K) :
    ρ ((ginv (point c u) * g c * g (some u)) 1 0) = 0 := by
  rw [← reduce_residue hs]
  change ZMod.castHom _ K (((ginv (point c u) * g c * g (some u)).map ρₛ) 1 0) = 0
  rw [Matrix.map_mul, Matrix.map_mul, hg.finite]
  cases c with
  | none =>
    rw [point, hg.inverse_finite, hg.infinity, Matrix.mul_one, Matrix.mul_fin_two]
    simp
  | some c =>
    by_cases hu : u = 0
    · subst u
      simp [point, hg.inverse_infinity, hg.finite, hg.zero]
    · rw [point, ite_eq_right hu, hg.inverse_finite, hg.finite, Matrix.mul_fin_two,
        Matrix.mul_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
        map_neg, map_one, map_zero, reduce_residue hs, hv]
      simp [sub_eq_add_neg, inv_mul_cancel₀ hu]

end PaperLean.LocalMatrix
