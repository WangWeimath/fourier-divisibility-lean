module
public import PaperLean.Filtration
public import PaperLean.Shifts

/-!
# From a single graded layer to the whole residue filtration

The finite sums are truncated in X at the original cutoff, not at a
graded cutoff. We prove that the resulting output determines every
input layer by descending through the possible residues.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {a j k n q : ℕ}
local notation "K" => ZMod p

def embedLayer (p q j : ℕ) [Fact p.Prime] :
    (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun f := X^j * expand (ZMod p) q f
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp

theorem embed_coeff (f : K[X]) (hq : 0 < q) (j i : ℕ) :
    (embedLayer p q j f).coeff (i*q+j) = f.coeff i := by
  change (X^j * expand K q f).coeff (i*q+j) = _
  rw [coeff_X_pow_mul, coeff_expand_mul hq]

theorem embed_off (f : K[X]) (hj : j < q) (i : ℕ) (hi : i%q ≠ j) :
    (embedLayer p q j f).coeff i = 0 := by
  change (X^j * expand K q f).coeff i = 0
  rw [coeff_X_pow_mul']
  split
  · rename_i h
    rw [coeff_expand (by omega : 0 < q), ite_eq_right]
    rintro ⟨b,hb⟩
    apply hi
    rw [show i = q*b+j by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · rfl

private theorem embed_C (c : K) (w : K[X]) :
    embedLayer p q j (C c*w) = C c * embedLayer p q j w := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private theorem embed_two (w : K[X]) :
    embedLayer p q j (2*w) = 2 * embedLayer p q j w := by
  rw [two_mul, map_add, two_mul]

def localTerm (q n j : ℕ) (c : K) (f g : K[X]) : K[X] :=
  cut n c (embedLayer p q j (∑ r ∈ Icc 1 (p-1), finiteShift c r f g))

/-- Two times the output at the original degree bound n-1 of a pair
X^j f(X^q), X^j g(X^q). All r-shifts and all b,c are still present. -/
def layerOutput (q n j : ℕ) (f g : K[X]) : K[X] × K[X] :=
  (2 * embedLayer p q j g + ∑ c, localTerm q n j c f g,
   -(2 * embedLayer p q j f) + (∑ c, C c * localTerm q n j c f g) +
     (embedLayer p q j (∑ r ∈ Icc 1 (p-1), infinityShift r f g)) /ₘ X^(p*q))

private theorem term_coeff (hp5 : 5 ≤ p) (hj : j < p^a) (hn : j < n)
    (hk : k = (n-1-j) / p^a + 1) (i : ℕ) (hi : j ≤ i % p^a) (f g : K[X]) (c : K) :
    (localTerm (p^a) n j c f g).coeff i =
      (embedLayer p (p^a) j (cut k c (W f g c))).coeff i := by
  rw [localTerm, finite_shifts hp5]
  have hh := cut_expand hj hn hk c (W f g c) i hi
  rw [coeff_sub, sub_eq_zero] at hh
  exact hh

/-- The full output equals the claimed graded map modulo lower residues. -/
theorem layer_coeff (hp5 : 5 ≤ p) (hj : j < p^a) (hn : j < n)
    (hk : k = (n-1-j) / p^a + 1) (i : ℕ) (hi : j ≤ i % p^a) (f g : K[X]) :
    (layerOutput (p^a) n j f g).1.coeff i =
      (embedLayer p (p^a) j (total k f g).1).coeff i ∧
    (layerOutput (p^a) n j f g).2.coeff i =
      (embedLayer p (p^a) j (total k f g).2).coeff i := by
  have hinf (w : K[X]) : (embedLayer p (p^a) j w) /ₘ X^(p*p^a) =
      embedLayer p (p^a) j (high p w) := infinity_expand hj p w
  simp only [layerOutput, total, hinf]
  simp only [infinity_shifts hp5, map_neg, map_add, map_sum, embed_two, embed_C,
    coeff_add, coeff_neg, finsetSum_coeff, coeff_C_mul,
    term_coeff hp5 hj hn hk i hi f g, sub_eq_add_neg, and_self]

theorem layer_zero (q n j : ℕ) :
    layerOutput q n j (0 : K[X]) 0 = 0 := by
  simp [layerOutput, localTerm, finiteShift, infinityShift, cut]

/-- Each layer can have a different length. -/
abbrev Layers (p q n : ℕ) [Fact p.Prime] :=
  (j : Fin q) → degreeLT (ZMod p) ((n-1-j.val)/q+1) × degreeLT (ZMod p) ((n-1-j.val)/q+1)

def assemble (v : Layers p q n) : K[X] × K[X] :=
  (∑ i : Fin q, (layerOutput q n i.val (v i).1.val (v i).2.val).1,
   ∑ i : Fin q, (layerOutput q n i.val (v i).1.val (v i).2.val).2)

/-- A highest nonzero layer is detected by the coefficients of its residue
class, since every lower layer has zero coefficients there. -/
theorem highest (hp5 : 5 ≤ p) (hn : p^a ≤ n) (v : Layers p (p^a) n)
    (t : Fin (p^a)) (ht : ∀ i, t < i → v i = 0) (b : ℕ) :
    let w := total ((n-1-t.val)/(p^a)+1) (v t).1.val (v t).2.val
    (assemble v).1.coeff (b*p^a+t.val) = w.1.coeff b ∧
    (assemble v).2.coeff (b*p^a+t.val) = w.2.coeff b := by
  let m := b*p^a+t.val
  have hm : m % (p^a) = t.val := by
    rw [show m = p^a*b+t.val by unfold m; rw [mul_comm b], Nat.mul_add_mod,
      Nat.mod_eq_of_lt t.isLt]
  have ht' : t.val < n := lt_of_lt_of_le t.isLt hn
  have hg := layer_coeff hp5 t.isLt ht' rfl m hm.ge (v t).1.val (v t).2.val
  have hq : 0 < p^a := pow_pos hp.out.pos _
  dsimp only [m] at hg
  rw [embed_coeff _ hq, embed_coeff _ hq] at hg
  have hz (i : Fin (p^a)) (hi : i ≠ t) :
      (layerOutput (p^a) n i.val (v i).1.val (v i).2.val).1.coeff m = 0 ∧
      (layerOutput (p^a) n i.val (v i).1.val (v i).2.val).2.coeff m = 0 := by
    rcases lt_or_gt_of_ne hi with h | h
    · have hv := layer_coeff hp5 i.isLt (lt_of_lt_of_le i.isLt hn) rfl m
        (hm.symm ▸ (show i.val ≤ t.val from h.le)) (v i).1.val (v i).2.val
      have hne : m % (p^a) ≠ i.val := by rw [hm]; exact fun he => hi (Fin.ext he.symm)
      rw [hv.1, hv.2, embed_off _ i.isLt _ hne, embed_off _ i.isLt _ hne]
      exact ⟨rfl,rfl⟩
    · rw [ht i h]
      simp only [Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, layer_zero, coeff_zero,
        and_self]
  simp only [assemble, finsetSum_coeff]
  rw [sum_eq_single_of_mem t (mem_univ _) (fun i _ hi => (hz i hi).1),
      sum_eq_single_of_mem t (mem_univ _) (fun i _ hi => (hz i hi).2)]
  exact hg

/-- Inverse preservation of the filtration. The output below residue s
forces every input coordinate of residue at least s to vanish. -/
theorem inverse_below (hp5 : 5 ≤ p) (hn : p^a ≤ n)
    (hk : ∀ i : Fin (p^a), (n-1-i.val)/(p^a)+1 = p ∨ (n-1-i.val)/(p^a)+1 = p-1)
    (v : Layers p (p^a) n) (s : ℕ)
    (h₁ : Below (p^a) s (assemble v).1) (h₂ : Below (p^a) s (assemble v).2) :
    ∀ i : Fin (p^a), s ≤ i.val → v i = 0 := by
  classical
  intro i hi
  by_contra h
  let T : Finset (Fin (p^a)) := univ.filter (fun j => v j ≠ 0)
  have hh : i ∈ T := mem_filter.mpr ⟨mem_univ _,h⟩
  let t := T.max' ⟨i,hh⟩
  have htop : v t ≠ 0 := (mem_filter.mp (T.max'_mem ⟨i,hh⟩)).2
  have hst : s ≤ t.val := hi.trans (show i ≤ t from T.le_max' _ hh)
  have ht (j : Fin (p^a)) (hj : t < j) : v j = 0 := by
    by_contra hne
    exact hj.not_ge (T.le_max' j (mem_filter.mpr ⟨mem_univ _,hne⟩))
  have hz : total ((n-1-t.val)/(p^a)+1) (v t).1.val (v t).2.val = 0 := by
    have hc (b : ℕ) : s ≤ (b*p^a+t.val) % (p^a) := by
      rw [mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      exact hst
    apply Prod.ext
    · ext b
      rw [← (highest hp5 hn v t ht b).1, h₁ _ (hc b)]
      rfl
    · ext b
      rw [← (highest hp5 hn v t ht b).2, h₂ _ (hc b)]
      rfl
  obtain ⟨hf,hg⟩ := total_kernel hp5 _ (hk t) (v t).1 (v t).2 hz
  exact htop (Prod.ext hf hg)

/-- Trivial kernel of the entire filtered sum for n = p*q-t+1. -/
theorem assemble_kernel (hp5 : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (htq : t ≤ p^a)
    (v : Layers p (p^a) (p*p^a-t+1)) (h : assemble v = 0) : v = 0 := by
  have ha : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
  have hn : p^a ≤ p*p^a-t+1 := by omega
  have hk (i : Fin (p^a)) : (p*p^a-t+1-1-i.val)/(p^a)+1 = p ∨
      (p*p^a-t+1-1-i.val)/(p^a)+1 = p-1 := by
    rw [Nat.add_sub_cancel, layer_size hp5 ht htq i.isLt]
    split <;> simp
  funext i
  exact inverse_below hp5 hn hk v 0 (by rw [h]; intro j _; rfl) (by rw [h]; intro j _; rfl) i
    (Nat.zero_le _)

end PaperLean.Graded

