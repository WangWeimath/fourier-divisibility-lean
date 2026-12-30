# From the cusp tree to the height estimates

This guide connects [§4.5 and Appendices A and B of the paper](https://arxiv.org/abs/2612.46162v1) with the statements in [AppendixSymbols.lean](../PaperLean/AppendixSymbols.lean) and [AppendixTheorems.lean](../PaperLean/AppendixTheorems.lean). The [local calculations](AppendixLean.md) give the matrix proofs used in the middle of the argument.

## What a caller supplies

[Manuscript.lean](../PaperLean/Manuscript.lean) gives the final statements in `PaperLean.Manuscript` for an integer-valued family `J : ι → ℤ`. The value of the weight parameter is `J i` or `J i + 1/2` according to the branch. Theorem `weight_formula` verifies the weight convention in every characteristic-zero field. Negative initial terms are allowed. Theorem `eventual_weight` proves compatibility with the natural-number indices of `PaperLean.Appendix`.

Throughout, $p\ge5$ is prime, $4\mid L$ and $p\nmid L$. The classical weight is $k=\kappa+2$.

| Parameter | Interpretation |
| --- | --- |
| `u : Symbols.Setup L p` | A choice of representatives. Use `Symbols.ordinary hL hc` for $4\mid L$ and $\gcd(L,p)=1$. [Height independence](../PaperLean/SymbolSeries.lean) permits any precision or valid choice of lifts. |
| `ψ : DirichletCharacter ℤ_[p] L` | The tame character. The action uses its inverse, extended to $\mathbb Q_p$. For $\psi^2=1$ the factor is $\psi$ itself. |
| `symbolHeight u ψ κ s` | $\log_p\lVert\det(1-ZU'_p)\rVert_{p^s}$ for the partial symbols. Its definition uses [Mathlib's polynomial Gauss norm](../PaperLean/GaussHeight.lean). |
| `d p L` and `c p L` | $d_L=(p+1)I(L)/6$ and $c_L=(p+1)I(L)/24$, with $I(L)$ the subgroup index in $\mathrm{SL}_2(\mathbb Z)$. |
| `J : ι → ℕ` and `l : Filter ι` | The lower-level interface takes the natural part of the signed integer parameter after eventual nonnegativity. The filter specifies the two limits. For an ordinary sequence take `ι = ℕ` and `l = Filter.atTop`. |

The normalized action is defined in all weights. Theorem `Symbols.full_equivariance` identifies it with the usual condition on every representative of $\Gamma_0(Lp)$ at the correct parity. The final cusp-form statements require `ψ.IsQuadratic` and the branch parity.

## The free basis at level L

The library proves the special case of Proposition 2.15 (`proposition_partial-free`) used in the paper. The general statement about arbitrary torsion-free subgroups is outside this construction.

1. [EvenCusps.lean](../PaperLean/EvenCusps.lean) defines an even-denominator cusp using projective pairs. In [CuspCoordinates.lean](../PaperLean/CuspCoordinates.lean), a primitive pair $(x,y)$ with $x$ odd represents $x/(2y)$. Its squared norm $x^2+y^2$ depends only on the cusp.
2. Join two vertices when $\det(u,v)=\pm1$. The identity $|u|^2|v|^2=(u\cdot v)^2+1$ and a centred Bézout solution give a strictly smaller neighbour for every cusp except infinity. For two smaller neighbours $v,w$, the parity condition makes $\det(v,w)$ even, while the dot product bounds give $|\det(v,w)|<2$. Thus the neighbours coincide. See [CuspDescent.lean](../PaperLean/CuspDescent.lean).
3. The edge joining $\infty$ and $1/2$ has a free transitive orbit on the edges under $\Gamma_0(4)/\{\pm1\}$. [CuspEdges.lean](../PaperLean/CuspEdges.lean) uses $y$ modulo two to distinguish its endpoints. [CuspBasis.lean](../PaperLean/CuspBasis.lean) proves independence by taking a maximal endpoint in a finite relation. Descent proves spanning.
4. [FourFrame.lean](../PaperLean/FourFrame.lean) gives the generator $[\infty]-[1/2]$. [LevelIndex.lean](../PaperLean/LevelIndex.lean) verifies the six cosets at level four. Restriction to level $L$ in [FreeFrame.lean](../PaperLean/FreeFrame.lean) yields the `Frame` with $r_L=I(L)/6$ generators.

This proof works at every positive level divisible by four. It does not use $p\ge5$.

## The operator and its coefficients

[SymbolSpace.lean](../PaperLean/SymbolSpace.lean) takes the kernel of augmentation as the divisor group. A symbol is an equivariant integral-linear map from this group to the coefficient space of polynomials of degree at most $\kappa$. Evaluation on a frame gives free coordinates.

[SymbolCosets.lean](../PaperLean/SymbolCosets.lean) constructs the first frame at level $Lp$. [Normalizer.lean](../PaperLean/Normalizer.lean) and [SecondBasis.lean](../PaperLean/SecondBasis.lean) give the second frame by the Atkin–Lehner action. [DoubleCoset.lean](../PaperLean/DoubleCoset.lean) proves both inclusions and disjointness for the representatives used by [SymbolHecke.lean](../PaperLean/SymbolHecke.lean). [SymbolInvariance.lean](../PaperLean/SymbolInvariance.lean) proves invariance of this endomorphism under a change of representatives.

The unit change-of-basis determinant and polynomial entry condition are theorems in [SymbolCoordinates.lean](../PaperLean/SymbolCoordinates.lean). The equation for the values follows in [SymbolMatrix.lean](../PaperLean/SymbolMatrix.lean). [SymbolHeights.lean](../PaperLean/SymbolHeights.lean) then applies the finite calculation. [ChangeScalars.lean](../PaperLean/ChangeScalars.lean) proves compatibility with a general ring homomorphism, including the embedding of $\mathbb Z_p$ into $\mathbb Q_p$. [SymbolSigns.lean](../PaperLean/SymbolSigns.lean) checks the central signs and inverse character.

## The two limits and the derivative

Write $J_i$ for the integer part, $\varepsilon\in\{0,1\}$ and $J_i^*=J_i+\varepsilon/2$. The integer branch has $\varepsilon=0$. The quadratic branch has $\varepsilon=1$. [ApproachLimits.lean](../PaperLean/ApproachLimits.lean) proves that the two limits in the paper are equivalent to $J_i\to\infty$ and eventual divisibility $p^e\mid 2J_i+\varepsilon$ for each fixed $e$. At odd primes $J_i^*$ is $p$-adically integral. For example, `Approach.half_powers` verifies $J_i^*=p^i/2$.

[Approach.lean](../PaperLean/Approach.lean) defines `weightIndex` by taking the nonnegative part of $w+(p-1)J_i^*-2$. Its theorem `weight_eq` proves that adding two gives the original weight eventually. Put $h=\max(0,w-1)$ and $t=1+|w-1|$. For $\kappa$ the original weight index, the reduced index is $\kappa-2h$ and

$$
(\kappa-2h)+t=(p-1)J_i^*.
$$

The proof uses finite precision throughout the change of weight. [SymbolFamily.lean](../PaperLean/SymbolFamily.lean) obtains a fixed family of linear combinations of slash actions. [Bol.lean](../PaperLean/Bol.lean) and [WeightAction.lean](../PaperLean/WeightAction.lean) prove the divided derivative identity modulo a prescribed power. The binomial diagonal of the derivative need not be invertible modulo that power. [RadiusIntertwine.lean](../PaperLean/RadiusIntertwine.lean) compensates for the valuation of its determinant before cancellation. [RadiusCut.lean](../PaperLean/RadiusCut.lean) bounds the necessary truncation using principal minors. [WeightShift.lean](../PaperLean/WeightShift.lean) provides an explicit exponent and depth.

For each fixed $s$ the resulting bound, eventually in $i$, is

$$
0\le \mathcal H_{\kappa}(s+h)-\mathcal H_{\kappa-2h}(s)\le d_Lh(s+h).
$$

Here $\mathcal H_{\kappa}$ is the symbol height in classical weight $\kappa+2$. This proves the estimate used in Appendix B without constructing a determinant at negative weight.

### Identifying the low block

The estimate also admits exact forms. On the integral branch, [`Appendix.lemma_symbolshift`](../PaperLean/SymbolShift.lean) proves the equality of Lemma 4.11 (`lemma_symbolshift`) for $w\ge2$ at every fixed integral radius $S\ge h$. The extra term is precisely the height in weight $w$ at $S$. [LowStability.lean](../PaperLean/LowStability.lean) proves that the old columns agree with the low block modulo $p^m$ as soon as the weight difference is a multiple of $(p-1)p^m$.

For the quadratic branch, let $\chi$ be the Legendre symbol. [`Symbols.unit_limit`](../PaperLean/TwistLimit.lean) proves $u^{(p-1)J_i^*}\to\chi(\bar u)$ in $\mathbb Z_p$ for every unit $u$ and every odd prime. The polynomial congruence `twisted_power` also controls the nonconstant terms of the denominator. [`Setup.twistBlock`](../PaperLean/TwistBlock.lean) multiplies each summand in degree less than $h$ by the character of its own bottom right entry. Write $E_h(S)$ for the logarithmic Gauss norm of this block's reversed characteristic polynomial. In [QuadraticShift.lean](../PaperLean/QuadraticShift.lean), `quadratic_shift` and `twist_bound` give

$$
\mathcal H_{\kappa}(s+h)=E_h(s+h)+\mathcal H_{\kappa-2h}(s),\qquad
0\le E_h(S)\le d_LhS .
$$

The equality holds eventually for each fixed $s$. This identifies the entire bounded contribution in Appendix B.1, including its vanishing when $h=0$.

## Radii and error terms

* `Appendix.lemma_local` gives the exact formula for $w\le1$ at $n=p^j+w-1$. The order is first all sufficiently large $j$, then all sufficiently late terms of the approach, with the latter threshold allowed to depend on $j$.
* `Appendix.integral_symbols` gives the estimate at $p^j$ for every integer $w$. It uses monotonicity and the general row bound after weight reduction.
* `Symbols.quadraticRadius p w j` takes $a=j+t+4$. In the general case it returns $p^{a+1}-t+1+h$. At $p=5$ and $w=0,1,2$ it returns $250\cdot5^a-t+2+h$. The extra one in the latter radius is essential. [QuadraticSequence.lean](../PaperLean/QuadraticSequence.lean) proves divergence and covers every term of this sequence.
* [SharpBounds.lean](../PaperLean/SharpBounds.lean) gives $|2\mathcal H(S)-d_L S^2|\le d_L(2t+4)S$. The constant is uniform in the radius and in $J_i$.

## The comparison with cusp forms

`Appendix.Comparison u ψ F C` is the formulation of Lemma 4.9 (`lemma_twocopies`) for a real-valued height function $F(k,s)$ at nonnegative integer radius exponents. At the correct parity and $2s<\kappa$ it requires

$$
0\le \mathcal H_{\kappa}(s)-2F(\kappa+2,s)\le Cs.
$$

With this inequality as input, `Appendix.quadratic_bound` gives the error coefficient $d_L(2t+4)/4+C/2$. The theorem `Appendix.proposition_quadratic` quantifies over a single divergent sequence and a uniform constant. The corresponding power-sequence statement is `Appendix.classsharp`.

### Deriving the comparison from classical data

[ClassicalComparison.lean](../PaperLean/ClassicalComparison.lean) offers an alternative in which no height estimate is supplied. A `Tame p` gives a dimension $r_k$ and a matrix $T_k$ over $\mathbb Q_p$ for each classical weight $k$. Set $a=\psi(p)$, $D_M=\det(1-ZM)$ and

$$
A=a^{-1}\begin{pmatrix} T_k & I \\ -a p^{\kappa+1}I & 0 \end{pmatrix},
\qquad k=\kappa+2 .
$$

For each $\kappa>0$ of the required parity, `ClassicalData u ψ T b` asks for a matrix $B$ of size $m$ with the following properties.

1. The quotient satisfies $B^2=a^{-1}p^\kappa I$.
2. The dimension bound is $d_L(\kappa+1)\le 2(2r_k+m)+b$ with the same $b$ in all weights.
3. After an extension of the coefficient field, $(D_A D_B)^2$ divides the reversed characteristic polynomial of the partial-symbol operator.

[DegreeTransfer.lean](../PaperLean/DegreeTransfer.lean) descends divisibility to $\mathbb Q_p$ and bounds the degree of the remaining factor by $b$. The [old determinant identity](../PaperLean/OldDeterminant.lean) and [Gauss norm identities](../PaperLean/OldNew.lean) show that, for $2s<\kappa$, $D_A$ has the norm of $D_{T_k}$ and $D_B$ has norm one. The [residual factor](../PaperLean/ClassicalFactors.lean) has integral coefficients by the unit-radius norm of the symbol series. Its height lies between zero and $bs$. These steps give `Appendix.two_copies` and hence `quadratic_of_classical_data` and `sharp_of_classical_data`.

### Deriving the determinant data from maps and traces

[`CuspData`](../PaperLean/CuspData.lean) goes one step further back. It assumes the following data for each positive $\kappa$ of the required parity.

* Choose coordinates on the higher-level space adapted to the two degeneracy maps $f\mapsto f$ and $f\mapsto V_p f$. The old space has dimension $2r_k$ and the remaining summand has dimension $m$. The same one-sided dimension bound as above is required.
* In [`TraceSystem`](../PaperLean/TraceSystem.lean), write $W=p^{k/2-1}W_p$ for the scaled Atkin–Lehner matrix and $R$ for the trace to the lower level followed by inclusion. The old space is stable under $W$, the image of $R$ lies in the old space, and $W^2=a^{-1}p^\kappa I$. The two trace formulas read $U'_p=W(R-I)$ and $(R-I)W=a^{-1}U_p$. The old block of $U_p$ is the matrix $aA$ above.
* Over an extension field there is an invariant subspace of the symbol matrix and an equivariant surjection from it onto two copies of the higher-level operator. [`Transfer.Subquotient`](../PaperLean/Subquotient.lean) encodes this using an injective matrix and a surjective matrix, each intertwining the actions.

The identity $\det(I-ZXY)=\det(I-ZYX)$ switches the order of the trace factors. The resulting upper triangular blocks are $A$ and $-W_{22}$. The square of the second block is the required scalar matrix. The proof of `Subquotient.divides` splits the underlying vector-space maps to obtain divisibility, with no equivariant splitting assumption. Theorems `classical_of_cusp_data` and `comparison_of_cusp_data` give the two earlier interfaces. In particular `Manuscript.proposition_quadratic` requires no input height estimate or polynomial divisor.

To apply the result to cusp forms one must supply $T_k$ on $S_k(L,\psi)$ and verify the hypotheses for the classical operators. The construction of these spaces and the requisite Eichler–Shimura, old/new and dimension theorems remain external. All symbol statements are independent of these inputs.

## Reuse at other primes

Use [`import PaperLean.Common`](../PaperLean/Common.lean) to load the shared constructions without the two large witnesses at five. The [representative interface](../PaperLean/Representatives.lean), change of coefficients, [principal-minor bounds](../PaperLean/RowBounds.lean), [truncated determinant](../PaperLean/LocalDeterminant.lean) and [exact shift for a family](../PaperLean/LowStability.lean) retain their individual hypotheses.

For a proposed rectangular product $A B=D$ over $\mathbb Z/m\mathbb Z$, [`Packed.checkProduct_sound`](../PaperLean/PackedMatrix.lean) turns a successful Boolean test into an equality of matrices. Its parameters `b` and `w` control the bound for each digit of $B$ and the comparison width. `Packed.fits` checks the arithmetic budget, including $m\le1024$, $1024+m2^w\le2^{32}$ and $k m2^b<2^{32}$ for the inner dimension $k$. The checker also verifies the digit bound on $B$. [CommonAudit.lean](../scripts/CommonAudit.lean) exercises this API at $m=81$ and checks that no large witness is imported.

The next step after a finite product check is [`PadicWitness.simultaneous`](../PaperLean/PadicWitness.lean). Let $m\ge1$ and suppose the two identities

$$
A B=p^e I,\qquad R B=p^e Y_0
$$

hold modulo $p^{e+m}$. The theorem constructs integral matrices $D$ and $Y$ with $AD=DA=p^e I$ and $YA=R$. They satisfy $D\equiv B$ and $Y\equiv Y_0$ modulo $p^m$. It also gives $D=p^e A^{-1}$ over the fraction field and $v_p(\det A)\le e\dim A$. If the given row identity is $Y_0 A=R$, use `lift_solution`.

For $e=m=2$, [`Five.System.signed_precision`](../PaperLean/FivePrecision.lean) recovers the residues modulo $25$ of the exact scaled inverse and omitted rows for the signed block in Appendix B.3. The shared audit tests the lifting argument at $p=2$ and $p=3$. In the example modulo $81$, $18\cdot5\equiv9$ and $27\cdot5\equiv9\cdot6$. Thus the exact solutions $1/2$ and $3/2$ have residues $5$ and $6$ modulo $9$.

A new prime still needs its own local identities and, where relevant, its own finite data. The two appendix results retain $p\ge5$.
