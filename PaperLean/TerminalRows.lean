module

public import PaperLean.TerminalEntries
public import PaperLean.Transport

/-!
# The second cutoff alternative in Appendices A.4 and B.2

The inverse of the connecting map carries the last low degree into
the lower residue classes. By the entry estimate, the middle block
annihilates this part of the lattice modulo p². Cancelling one factor
of p gives the required vanishing of the last columns of Y modulo p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Graded Matrix Coordinates Connecting Untwisted Truncation Finset

variable {p : ℕ} [hp : Fact p.Prime] {a r t d n : ℕ} {J H : Type*}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "P" => (p*p^a)
local notation "q" => (p^a)
local notation "N" => (P-t+1)
local notation "s" => ((P-t)%q+1)
local notation "L" => Ix p r N
local notation "Ω" => ((L ⊕ J) ⊕ H)
local notation "lo" => (fun i : L => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun j : J => (Sum.inl (Sum.inr j) : Ω))

/-- A family of rows of degree k in the original point and degree indices. -/
def RowComparison (M : Matrix J (Ix p r n) R) (u χ : K → R) (t k : ℕ) : Prop :=
  ∀ j : J, ∃ α : Fin r, ∃ z : Option K, ∀ i,
    ρ₂ (M j i) = if α=i.1 then ρ₂ (entry u χ t (k,z) (i.2.1.val,i.2.2)) else 0

variable {u χ : ZMod p → ℤ_[p]}

theorem RowComparison.dvd {M : Matrix J L R} {k : ℕ}
    (h : RowComparison M u χ t k) (htq : t ≤ q) (hk : N ≤ k) (hkp : k < P)
    (j : J) (i : L) {l : ℕ} (hl : l=1 ∨ l=2 ∧ k=N ∧ i.2.1.val%q < N%q) :
    (p : R)^l ∣ M j i := by
  obtain ⟨b,z,he⟩ := h j
  let A := if b=i.1 then entry u χ t (k,z) (i.2.1.val,i.2.2) else 0
  have hd : (p : R)^2 ∣ M j i - A := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      sub_eq_zero, he i]
    unfold A
    split <;> simp
  have ha : (p : R)^l ∣ A := by
    unfold A
    split
    · have ht := htq.trans (Nat.le_mul_of_pos_left q hp.out.pos)
      exact entry_dvd u χ z i.2.2 ht i.2.1.isLt hk hkp hl
    exact dvd_zero _
  simpa only [sub_add_cancel] using dvd_add
    ((pow_dvd_pow (p : R) (by omega : l ≤ 2)).trans hd) ha

theorem RowComparison.zero {M : Matrix J L R} {k : ℕ}
    (h : RowComparison M u χ t k) (htq : t ≤ q) (hk : N ≤ k) (hkp : k < P) :
    M.map ρ = 0 := by
  ext j i
  rw [Matrix.map_apply, Matrix.zero_apply, zero_iff_dvd]
  simpa only [pow_one] using h.dvd htq hk hkp j i (Or.inl (rfl : 1=1))

/-- Return from kernel coordinates to the original indices. Both the
substitution at a finite point and reversal preserve the residue bound. -/
theorem original_support {F : (Ix p r n → K) →ₗ[K] (Ix p r n → K)}
    (c : Chart F d r n) (hs : c.source = source id r n)
    (hd₀ : 0 < d) (hd : d < p-1) (v : F.ker)
    (hv : ∀ b j, Below q ((n-1)%q+1) (poly (fun i => c.kernel hd₀ hd v (b,i) j)))
    (z : Ix p r n) (hz : (n-1)%q+1 ≤ z.2.1.val%q) :
    v.val z = 0 := by
  rcases z with ⟨b,i,_ | z⟩
  swap
  · have hw := kernel_support c hd₀ hd v b (hv b) z
    rw [hs] at hw
    let w := fun j => (source (id : K → K) r n v.val (b,j)).1 z
    have hw' : Below q ((n-1)%q+1) (poly (Coordinates.substitute z n w)) := by
      rw [substitute_poly]
      exact hw.substitute z
    have he : Coordinates.substitute z n w =
        Coordinates.reverse K n (fun j => v.val (b,j,some z)) :=
      substitute_inv z (Coordinates.reverse K n (fun j => v.val (b,j,some z)))
    rw [he] at hw'
    have hz' := below_poly_iff.mp (Below.reverse (n := n) (u := Coordinates.reverse K n (fun j => v.val (b,j,some z)))
      (pow_pos hp.out.pos a) hw') i hz
    simpa [Coordinates.reverse] using hz'
  · have he : c.kernel hd₀ hd v (b,i) = 0 :=
      funext fun j => below_poly_iff.mp (hv b j) i hz
    have h := c.kernel_spec hd₀ hd v (b,i)
    rw [he, map_zero, map_zero, hs] at h
    exact (congrArg Prod.snd h).symm

private theorem last_input {F : (L → K) →ₗ[K] (L → K)}
    (c : Chart F d r N) (hg : c.target = target id r N)
    (hd₀ : 0 < d) (hd : d < p-1) (i : L) (hi : i.2.1.val+1=N)
    (b : Fin r) (k : Fin (d+1)) :
    Below q s (poly (fun j => c.cokernel hd₀ hd (F.range.mkQ (red (Pi.single i 1))) (b,j) k)) := by
  have he : ∀ b (j : Fin N) z, j.val ≠ N-1 → red (Pi.single i (1 : R)) (b,j,z) = 0 := by
    intro b j z hj
    have hn : (b,j,z) ≠ i := by
      intro h
      rw [← h] at hi
      change j.val+1=N at hi
      omega
    simp [red, hn]
  simp_rw [Chart.cokernel_mk, hg]
  exact last_moments a _ he b k

private theorem cutoff_of_inverse {F : (L → K) →ₗ[K] (L → K)} {V : Matrix Ω Ω R} {e : Ω → ℕ}
    {hA : Presents (V.submatrix lo lo) F}
    (ht : 2 ≤ t) (htq : t ≤ q)
    (he : ∀ i, e (lo i) = i.2.1.val)
    (hm : RowComparison (V.submatrix mid lo) u χ t N)
    (c : Chart F d r N) (hs : c.source = source id r N)
    (hd₀ : 0 < d) (hd : d < p-1)
    (hinj : Function.Injective (boundary hA))
    (hinv : ∀ (v : F.ker) (i : L), i.2.1.val+1=N →
      boundary hA v = F.range.mkQ (red (Pi.single i 1)) →
      ∀ b j, Below q s (poly (fun k => c.kernel hd₀ hd v (b,k) j))) :
    CutoffTest V e N := by
  have hP := htq.trans (Nat.le_mul_of_pos_left q hp.out.pos)
  have hlt : N < P := by omega
  have hres : N%q = s := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (last_residue hp.out.pos ht htq).2]
  obtain ⟨S,hS,_⟩ := scaled_inverse hA hinj
  right
  intro Y hY j i hi
  rw [he] at hi
  have hv : V.submatrix lo lo *ᵥ S.col i = (p : R) • Pi.single i 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, hS, smul_mulVec, one_mulVec]
  have hk : red (S.col i) ∈ F.ker := by
    rw [LinearMap.mem_ker, ← hA, hv, red_p]
  let v : F.ker := ⟨red (S.col i),hk⟩
  have hu := hinv v i hi (boundary_eq hA rfl hv)
  have hsq : (p : R)^2 ∣ (V.submatrix mid lo * S) j i := by
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun z _ => ?_
    by_cases hb : z.2.1.val%q < N%q
    · exact dvd_mul_of_dvd_left (hm.dvd htq le_rfl hlt j z (Or.inr ⟨rfl,rfl,hb⟩)) _
    rw [hres] at hb
    have hx : (p : R) ∣ S z i := (zero_iff_dvd _).mp
      (original_support (a := a) c hs hd₀ hd v hu z (le_of_not_gt hb))
    have hy := hm.dvd htq le_rfl hlt j z (Or.inl (rfl : 1=1))
    rw [pow_one] at hy
    rw [pow_two]
    exact mul_dvd_mul hy hx
  rw [hY, Matrix.mul_assoc, hS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul, pow_two, mul_dvd_mul_iff_left (NeZero.ne (p : R))] at hsq
  exact hsq

/-- Appendix A.4 for t ≥ 2, using the middle row of the local matrix.
The reduced action and the two coordinate identifications come from
the low-block comparison. -/
theorem cutoff_untwisted {F : (L → K) →ₗ[K] (L → K)} {V : Matrix Ω Ω R} {e : Ω → ℕ}
    {hA : Presents (V.submatrix lo lo) F}
    (hp5 : 5 ≤ p) (ht : 2 ≤ t) (htq : t ≤ q)
    (he : ∀ i, e (lo i) = i.2.1.val)
    (hm : RowComparison (V.submatrix mid lo) u χ t N)
    (data : AppendixA.Expansion hA r a t) (c : Chart F 1 r N)
    (hs : c.source = source id r N) (hg : c.target = target id r N)
    (hin : data.input = c.affineInput hp5 (bound hp5 htq) (pow_pos hp.out.pos a))
    (hout : data.output = c.affineOutput hp5) :
    CutoffTest V e N := by
  have ht' : 1 ≤ t := by omega
  have hn := bound hp5 htq
  have hq := pow_pos hp.out.pos a
  refine cutoff_of_inverse ht htq he hm c hs (by decide) (by omega)
    (AppendixA.expansion_injective hp5 ht' htq data) ?_
  intro v i hi hv b j
  have heq := data.formula v b
  rw [hv, hout] at heq
  have hzero (k : Fin 2) : Below q s
      (2 * poly (fun l => c.cokernel (by decide) (by omega)
        (F.range.mkQ (red (Pi.single i 1))) (b,l) k)) := by
    rw [two_mul]
    have hl := last_input c hg (by decide) (by omega) i hi b k
    exact hl.add hl
  have hsize (l : Fin q) : (N-1-l.val)/q+1 = p ∨ (N-1-l.val)/q+1 = p-1 := by
    rw [Nat.add_sub_cancel, layer_size hp5 ht' htq l.isLt]
    split <;> simp
  have hlow := Graded.inverse_below hp5 hn hsize (data.input v b) s
    (by rw [← heq]; exact hzero 0) (by rw [← heq]; exact hzero 1)
  apply (Residues.below_iff hn hq _ s).mpr
  intro l hl
  have hh := hlow l hl
  rw [hin] at hh
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl|rfl
  · exact congrArg Prod.fst hh
  · exact congrArg Prod.snd hh

/-- Appendix B.2 for t ≥ 2. The moment bound is applied simultaneously
to all d+1 coordinates on each copy of the low block. -/
theorem cutoff_quadratic {F : (L → K) →ₗ[K] (L → K)} {V : Matrix Ω Ω R} {e : Ω → ℕ}
    {hA : Presents (V.submatrix lo lo) F}
    (hp5 : 5 ≤ p) (ht : 2 ≤ t) (htq : t ≤ q)
    (he : ∀ i, e (lo i) = i.2.1.val)
    (hm : RowComparison (V.submatrix mid lo) u χ t N)
    (data : AppendixB.Expansion hA r d q t) (c : Chart F d r N)
    (hs : c.source = source id r N) (hg : c.target = target id r N)
    (hd₀ : 0 < d) (hd : d < p-1)
    (hin : data.input = c.twistedInput hd₀ hd (bound hp5 htq) (pow_pos hp.out.pos a))
    (hout : data.output = c.twistedOutput hd₀ hd (bound hp5 htq) (pow_pos hp.out.pos a)) :
    CutoffTest V e N := by
  have ht' : 1 ≤ t := by omega
  have hn := bound hp5 htq
  have hq := pow_pos hp.out.pos a
  refine cutoff_of_inverse ht htq he hm c hs hd₀ hd
    (AppendixB.expansion_injective hp5 hd₀ hd ht' htq data) ?_
  intro v i hi hv b j
  have hzero (l : Fin q) (hl : s ≤ l.val) : data.output (boundary hA v) b l = 0 := by
    rw [hv, hout]
    funext k
    have hh := (Residues.below_iff hn hq _ s).mp (last_input c hg hd₀ hd i hi b k) l hl
    exact congrArg Subtype.val hh
  have hlow := AppendixB.inverse_below hp5 hd₀ hd ht' htq data v b s hzero
  apply (Residues.below_iff hn hq _ s).mpr
  intro l hl
  have hh := hlow l hl
  rw [hin] at hh
  exact congrFun hh j

end PaperLean.LocalMatrix
