module

public import PaperLean.LayerCoordinates
public import PaperLean.Pairing
public import PaperLean.TwistedShifts
public import PaperLean.ChangeBasis

/-!
# From the ungraded quadratic shifts to the height

Each finite remainder is taken through degree n-1 in the original X
variable. We deduce the filtered comparison, including the shorter
layers, from the coefficient identities. The constant entries are the
digits of the point pairing over ℤ/p².
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset Graded Connecting Coordinates Matrix Local
variable {p : ℕ} [hp : Fact p.Prime] {n d r a t q j k : ℕ}
local notation "K" => ZMod p

/-- One input column on a single residue class. The finite remainder
still contributes to all lower classes. -/
def raw (q n i d j k : ℕ) (f : K[X]) : K[X] :=
  embedLayer p q i (C (Pairing.digit (Pairing.entry p d k j)) * f) +
    ((∑ c : K, C (c^k) * cut n c
      (embedLayer p q i (TwistedShifts.finite d j c * f))) +
      if k = d then embedLayer p q i (TwistedShifts.infinity d j f) else 0)

def graded (m d j k : ℕ) (f : K[X]) : K[X] :=
  C (if k+j=d then Pairing.coeff p d k else 0) * f +
    ((∑ c : K, C (c^k) * cut m c (Quadratic.R d j c * f)) +
      if k = d then Quadratic.infinity d j f else 0)

private theorem scalar_embed (q i : ℕ) (c : K) (v : K[X]) :
    embedLayer p q i (C c*v) = C c * embedLayer p q i v := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem raw_coeff (hd₀ : 0 < d) (hd : d < p-1) (hj : j ≤ d) (hk : k ≤ d)
    {i : ℕ} (hi : i < p^a) (hin : i < n) (f : K[X]) (l : ℕ) (hl : i ≤ l % p^a) :
    (raw (p^a) n i d j k f).coeff l =
    (embedLayer p (p^a) i (graded ((n-1-i)/p^a+1) d j k f)).coeff l := by
  unfold raw graded
  simp_rw [Pairing.digit_entry hd₀ hd hk hj, TwistedShifts.finite_eq hd₀ hd hj,
    TwistedShifts.infinity_eq hd₀ hd hj, map_add, map_sum, coeff_add, finsetSum_coeff]
  congr 1
  · congr 1
    · refine sum_congr rfl fun c _ => ?_
      have he := cut_expand hi hin rfl c (Quadratic.R d j c * f) l hl
      rw [coeff_sub, sub_eq_zero] at he
      rw [scalar_embed, coeff_C_mul, coeff_C_mul]
      exact congrArg (fun z => c^k * z) he
    · split <;> simp

def combined (v : AppendixB.Layers p d q n) (k : Fin (d+1)) : K[X] :=
  ∑ i : Fin q, ∑ j : Fin (d+1), raw q n i.val d j.val k.val (v i j).val

theorem highest (hd₀ : 0 < d) (hd : d < p-1) (hn : p^a ≤ n)
    (v : AppendixB.Layers p d (p^a) n) (b : Fin (p^a))
    (ht : ∀ i, b < i → v i = 0) (k : Fin (d+1)) (m : ℕ) :
    (combined v k).coeff (m*p^a+b.val) =
      (∑ j : Fin (d+1), graded ((n-1-b.val)/p^a+1) d j.val k.val (v b j).val).coeff m := by
  have hm : (m*p^a+b.val) % p^a = b.val := by
    rw [mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hq := pow_pos hp.out.pos a
  rw [combined, finsetSum_coeff, sum_eq_single_of_mem b (mem_univ _)]
  · rw [finsetSum_coeff, finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [raw_coeff hd₀ hd (by omega) (by omega) b.isLt (b.isLt.trans_le hn) _ _ hm.ge,
      embed_coeff _ hq]
  · intro i _ hne
    rw [finsetSum_coeff]
    refine sum_eq_zero fun j _ => ?_
    rcases lt_or_gt_of_ne hne with h|h
    · rw [raw_coeff hd₀ hd (by omega) (by omega) i.isLt (i.isLt.trans_le hn) _ _
        (by rw [hm]; exact h.le)]
      apply embed_off _ i.isLt
      rw [hm]
      exact fun he => hne (Fin.ext he.symm)
    · rw [ht i h]
      simp [raw, cut, TwistedShifts.infinity]

theorem system_eq (hd₀ : 0 < d) (hd : d < p-1) (hn : p^a ≤ n)
    (v : AppendixB.Layers p d (p^a) n) (b : Fin (p^a))
    (ht : ∀ i, b < i → v i = 0) (k : Fin (d+1)) (m : ℕ)
    (hs : (n-1-b.val)/p^a+1 = p ∨ (n-1-b.val)/p^a+1 = p-1) :
    (combined v k).coeff (m*p^a+b.val) =
      (AppendixB.system ((n-1-b.val)/p^a+1) d (Pairing.coeff p d)
        (fun j => (v b j).val) k).coeff m := by
  rw [highest hd₀ hd hn v b ht, AppendixB.system]
  split
  · rename_i he
    simp only [he, graded, Quadratic.column]
  · rename_i he
    simp only [hs.resolve_left he, graded, Quadratic.shortColumn]

variable {I : Type*} [Fintype I] {A : Matrix I I ℤ_[p]}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

/-- A comparison with the divided Taylor rows in the original variable.
For each kernel vector it suffices to check a single integral lift.
The constant term uses the complete point pairing, before the support
and translation calculation. -/
def MomentComparison (A : Matrix I I ℤ_[p]) (c : Chart F d r n)
    (hd₀ : 0 < d) (hd : d < p-1) (hn : p^a ≤ n) : Prop :=
  ∀ v : F.ker, ∃ x y : I → ℤ_[p],
    red x = v.val ∧ A *ᵥ x = (p : ℤ_[p]) • y ∧
      ∀ b k, poly (fun i : Fin n => c.readMoments (red y) (b,i) k) =
        combined (c.twistedInput hd₀ hd hn (pow_pos hp.out.pos a) v b) k

/-- The graded comparison and both coordinate maps are derived here.
No condition on an unknown matrix of constant coefficients is required. -/
def expansion (hp5 : 5 ≤ p) (hd₀ : 0 < d) (hd : d < p-1)
    (ht : 1 ≤ t) (htq : t ≤ p^a) (hA : Presents A F)
    (c : Chart F d r (p*p^a-t+1)) (hn : p^a ≤ p*p^a-t+1)
    (h : MomentComparison A c hd₀ hd hn) : AppendixB.Expansion hA r d (p^a) t where
  input := c.twistedInput hd₀ hd hn (pow_pos hp.out.pos a)
  output := c.twistedOutput hd₀ hd hn (pow_pos hp.out.pos a)
  M := Pairing.coeff p d
  first := Pairing.first hd₀ hd
  translation := Pairing.translation hd₀ hd
  formula v b i hi := by
    have hq := pow_pos hp.out.pos a
    obtain ⟨x,y,hx,hy,he⟩ := h v
    rw [boundary_eq hA hx hy]
    funext k
    ext m
    let u := fun j : Fin (p*p^a-t+1) => c.readMoments (red y) (b,j) k
    change (Residues.split p (p^a) (p*p^a-t+1) hn hq u i).val.coeff m = _
    rw [← Residues.sum_embed_coeff hq (fun l =>
      (Residues.split p (p^a) (p*p^a-t+1) hn hq u l).val) i m,
      Residues.split_reconstruct]
    change (poly u).coeff _ = _
    rw [show poly u = _ from he b k]
    apply system_eq hd₀ hd hn _ _ hi
    rw [Nat.add_sub_cancel, Graded.layer_size hp5 ht htq i.isLt]
    split <;> simp

omit hp in
theorem length_bound (hp5 : 5 ≤ p) (htq : t ≤ p^a) : p^a ≤ p*p^a-t+1 := by
  have h : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The elementary-divisor conclusion needs no block data above n. -/
theorem valuation [DecidableEq I] (hp5 : 5 ≤ p) (hd₀ : 0 < d) (hd : d < p-1)
    (ht : 1 ≤ t) (htq : t ≤ p^a) (hA : Presents A F)
    (c : Chart F d r (p*p^a-t+1))
    (h : MomentComparison A c hd₀ hd (length_bound hp5 htq)) :
    A.det ≠ 0 ∧ A.det.valuation = r*(d+1)*(p*p^a-t+1) := by
  let data := expansion hp5 hd₀ hd ht htq hA c (length_bound hp5 htq) h
  have hi := AppendixB.expansion_injective hp5 hd₀ hd ht htq data
  rw [← AppendixB.dimension hp5 ht htq, ← data.input.finrank_eq]
  exact det_valuation hA hi

end PaperLean.Twisted
