# A guide to the local calculations

This guide follows Appendices A and B of [arXiv:2612.46162v1](https://arxiv.org/abs/2612.46162v1). The table records both the printed numbers and the LaTeX labels. Declaration names omit the outer namespace `PaperLean`. See the [symbol guide](Symbols.md) for the classical hypotheses and [verification guide](Verification.md) for the commands.

## Cross-reference to the manuscript

| Paper | LaTeX label | Lean entry points |
| --- | --- | --- |
| [Lemma A.1](https://arxiv.org/pdf/2612.46162v1#page=73) | `lemma_local-kernel` | [`Local.affine_kernel`](../PaperLean/PointMatrix.lean), [`Coordinates.Chart.kernel` and `cokernel`](../PaperLean/Coordinates.lean) |
| [Lemma A.2](https://arxiv.org/pdf/2612.46162v1#page=75) | `lemma_local-graded` | [`AppendixA.Expansion.local_graded`](../PaperLean/FilteredBoundary.lean) and [`Graded.full_formula` and `short_formula`](../PaperLean/Moments.lean) |
| [Lemma A.3](https://arxiv.org/pdf/2612.46162v1#page=76) | `lemma_local-divisors` | [`LocalMatrix.T_smith` and `T_valuation`](../PaperLean/UntwistedMatrix.lean), [`LocalMatrix.T_expansion` and `AppendixA.Expansion.filteredEquiv`](../PaperLean/FilteredBoundary.lean) |
| [Lemma A.4](https://arxiv.org/pdf/2612.46162v1#page=76) | `lemma_local-determinant` | [`Truncation.local_determinant`](../PaperLean/LocalDeterminant.lean) |
| [Lemma 4.10](https://arxiv.org/pdf/2612.46162v1#page=44) | `lemma_local` | [`Manuscript.lemma_local`](../PaperLean/Manuscript.lean) and [`Appendix.lemma_local`](../PaperLean/AppendixSymbols.lean) |
| [Lemma B.2](https://arxiv.org/pdf/2612.46162v1#page=79) | `lemma_anti` | [`Quadratic.full_formula`](../PaperLean/QuadraticMoments.lean) and [`Quadratic.shortEquiv`](../PaperLean/ShortEquivalence.lean) |
| [Lemma B.3](https://arxiv.org/pdf/2612.46162v1#page=81) | `lemma_five-large` | [`Five.System.five_large` and `five_large_signed`](../PaperLean/FiveLarge.lean) |
| [Proposition B.1](https://arxiv.org/pdf/2612.46162v1#page=78) | `proposition_quadratic` | [`Manuscript.quadratic_symbols` and `Manuscript.proposition_quadratic`](../PaperLean/Manuscript.lean), [`Appendix.quadratic_of_cusp_data`](../PaperLean/CuspData.lean) |

For the filtration, `source s` and `target s` mean residue classes strictly below $s$. Use $s=j+1$ for $F_j$. The output records twice the moments, so `local_graded` gives the stated pair without dividing by two. For Proposition B.1, `quadratic_symbols` proves the symbol estimate. The passage to classical matrices uses the explicit [comparison data](../PaperLean/CuspData.lean).

## Results and hypotheses

Write $K=\mathbb F_p$, $R=\mathbb Z_p$, $q=p^a$, $P=pq$, $n=P-t+1$, $r=r_L$ and $d_L=(p+1)r$. For the two calculations with $D=P$ assume $p\ge5$ prime and $1\le t\le q$. The low block $A$ has degrees $0,\ldots,n-1$. Each degree has $r$ copies of $\mathbb P^1(K)$.

Put $d=(p+1)/2$. The two low-block theorems apply even at $p=5$ and $t=1,2$. The quadratic height at these parameters uses a different cutoff in the paper.

| Theorem | Additional hypotheses | Conclusion |
| --- | --- | --- |
| [`LocalMatrix.T_smith` and `T_valuation`](../PaperLean/UntwistedMatrix.lean) | None | The block $T$ has $2rn$ elementary divisors equal to $p$. |
| [`LocalMatrix.Tchi_smith` and `Tchi_valuation`](../PaperLean/QuadraticBlock.lean) | None | The block $T^\chi$ has $r(d+1)n$ elementary divisors equal to $p$. |
| [`LocalMatrix.full_untwisted` and `full_quadratic`](../PaperLean/FullHeights.lean) | The matrix is the explicit local matrix with its rows scaled by degree. In the quadratic case assume $p\ne5$ or $t\ge3$. | $\mathcal H_U(n)=d_L n(n+1)/2-v_p(\det A)$ |
| [`LocalMatrix.operator_untwisted` and `operator_quadratic`](../PaperLean/Operator.lean) | The signed polynomial operator satisfies the weight, basis and representative hypotheses below, with the same quadratic restriction. | The same height formula |
| [`LocalMatrix.values_untwisted` and `values_quadratic`](../PaperLean/EquationValues.lean) | The unsigned equation for $BU$ and the corresponding hypotheses below | The same height formula |
| [`LocalMatrix.coset_untwisted` and `coset_quadratic`](../PaperLean/CosetHeights.lean) | $L$ coprime to $p$, weight and basis hypotheses, and the same quadratic restriction | The same height formula for the full range of degrees with explicit integral representatives |
| [`Five.System.five_large_signed`](../PaperLean/FiveLarge.lean) | Weight and representatives at precision four, $Q=5^a$, $a\ge4$, $t\in\{1,2\}$ and $n=250Q-t+1$ | Integral $25A^{-1}$, the determinant bound and the omitted-row estimates for one copy |
| [`Five.System.coset_exceptional`](../PaperLean/FiveCoset.lean) | $L$ coprime to five, weight and basis hypotheses at $s=n+1$ | $\mathcal H_U(s)=d_L\sum_{i<n}(s-i)-v_5(\det A)$ with $v_5(\det A)\le 2d_Ln$ |

In the first two rows all remaining elementary divisors are $1$. The determinant is nonzero with valuation equal to the number of factors $p$, and $pA^{-1}$ is integral. In the last row the existential loss is identified with $v_5(\det A)$ in `values_exceptional`.

### A.1 and B.1. From the representatives to the local entries

For $\gcd(L,p)=1$, [IntegralRepresentatives.lean](../PaperLean/IntegralRepresentatives.lean) constructs integral representatives and their inverses in $\Gamma_1(L)$ at any precision $p^s$. The predicate `GammaOne` records determinant one and the three entry congruences. Choose $x$ divisible by $L$ with $x\equiv1\bmod p^s$. For an integral lift $z$ of the prescribed point modulo $p^s$, the construction uses

$$
g_b=\begin{pmatrix}1+(z-1)x&z-2-(z-1)x\\x&1-x\end{pmatrix},
\qquad g_\infty=I.
$$

[Projective.lean](../PaperLean/Projective.lean) implements the permutation of the affine parameters onto the complement of $c$. For finite $c$ it sends $0$ to infinity and $u\ne0$ to $c-u^{-1}$. For $c=\infty$ it sends $u$ to $u$. For the resulting point $b$, the lower left entry of $g_b^{-1}g_cg_u$ vanishes modulo $p$. For the integral representatives, [`cosetChange_stabilizer`](../PaperLean/CosetLevel.lean) proves all the entry conditions for $\Gamma_1(L)\cap\Gamma_0(Lp)$.

[EquationValues.lean](../PaperLean/EquationValues.lean) sums the polynomial action of $(g_b^{-1}g_cg_u)(g_u^{-1}g_0d_p)$ for a monomial supported at $b$. Cancellation and reindexing give each term with $b\ne c$ exactly once. The matrix $d_p=\operatorname{diag}(p,1)$ multiplies the coefficient in degree $i$ by $p^i$. Applying the signs $(-1)^{\kappa+i}$ to both sides of the equation for $BU$ preserves the hypotheses on the change of basis. [SymbolMatrix.lean](../PaperLean/SymbolMatrix.lean) proves this equation for the Hecke action on partial modular symbols.

[Representatives.lean](../PaperLean/Representatives.lean) proves the signed coefficient identity at precision $p^s$. Write $u_b$ for the point lifts. The entries before multiplication by the degree factors are coefficients of $(u_b-u_c+X)^{\kappa-j}$, $(u_c-X)^j$ or $X^j(u_bX-1)^{\kappa-j}$, according to the three off-diagonal cases. The hypotheses in [WeightHeights.lean](../PaperLean/WeightHeights.lean) use $n\le\kappa$ and $p^{a+3}\mid\kappa+t$. The untwisted case requires $(p-1)\mid\kappa+t$. The quadratic case requires $\kappa+t\equiv(p-1)/2\bmod(p-1)$.

[WeightPower.lean](../PaperLean/WeightPower.lean) controls the nonconstant coefficients of the weight factor. [PolynomialEntries.lean](../PaperLean/PolynomialEntries.lean) clears the inverse denominator in a truncated polynomial ring. The resulting coefficients modulo $p^2$ agree with [`LocalMatrix.entry`](../PaperLean/LocalMatrix.lean). For example, for distinct finite points the quadratic entry is

$$
\chi(b-c)(-1)^i\binom{t+j+i-1}{i}(u_b-u_c)^{-t-j-i}.
$$

The untwisted case uses the constant function $1$ and symmetric lifts. [QuadraticWeights.lean](../PaperLean/QuadraticWeights.lean) uses Teichmüller lifts modulo $p^2$ and the integer Legendre symbol. The difference $u_b-u_c$ need not be the chosen lift of $b-c$.

### The connecting map

Let $F=\bar A$. For $v\in\ker F$, lift $v$ to $x$ over $R$ and write $Ax=py$. The map

$$
\partial\colon\ker F\longrightarrow\operatorname{coker}F,
\qquad v\longmapsto[\bar y]
$$

is independent of the lift by [Connecting.lean](../PaperLean/Connecting.lean). In particular, matrices agreeing modulo $p^2$ induce the same map in common coordinates. [Transport.lean](../PaperLean/Transport.lean) transports the two expansion formulas along this congruence.

[Elementary.lean](../PaperLean/Elementary.lean) turns injectivity of $\partial$ into an integral diagonalization. In the notation of `Connecting.diagonalize`, $AP_1=Q_1D_S$ with $P_1,Q_1$ invertible over $R$. Here $D_S$ is `diagP p S`, which places $p$ in every position in $S$ and $1$ elsewhere. The size of $S$ is $\dim_K\ker F$. The same proof produces an integral matrix representing $pA^{-1}$ and identifies its image modulo $p$ with $\ker F$. This is the step where information modulo $p^2$ distinguishes the elementary factors $p$ and $p^2$.

## A.2 and B.2. Taylor coordinates

[Bases.lean](../PaperLean/Bases.lean) indexes the columns by `Fin r × Fin n × Option (ZMod p)`. The value `none` denotes infinity. The maps `Coordinates.source` and `Coordinates.target` implement the changes to $H$ and $G$ using substitution and reversal. Both are linear equivalences and commute with reduction.

[TaylorRows.lean](../PaperLean/TaylorRows.lean) proves `rows_iff`, which converts the truncated Taylor equations to a point matrix in each coefficient. [PointMatrix.lean](../PaperLean/PointMatrix.lean) gives its kernel and image by interpolation and Hasse derivatives. For $0<d<p-1$, one kernel vector and the corresponding output coordinates are

$$
H_b=\sum_{j=0}^{d} b^j f_j,\qquad H_\infty=f_d,\qquad
G\longmapsto\left(\sum_{c\in K} c^k G_c+[k=d]G_\infty\right)_{0\le k\le d}.
$$

Here $[k=d]$ is the indicator of $k=d$. Take $d=1$ in Appendix A and $d=(p+1)/2$ in Appendix B. In [Coordinates.lean](../PaperLean/Coordinates.lean), `Chart.kernel` and `Chart.cokernel` implement these isomorphisms for the entire reduced operator. The cokernel uses the quotient by the range. [LayerCoordinates.lean](../PaperLean/LayerCoordinates.lean) composes these coordinates with the residue decomposition. These results correspond to `lemma_local-kernel`, `equation_local-cokernel` and `equation_coordinates`.

## A.3. An explicit integral matrix

The direct construction in [Canonical.lean](../PaperLean/Canonical.lean) uses the signed representatives of [Reciprocal.lean](../PaperLean/Reciprocal.lean). Write $u_b$ for such a representative, $w(x)=u_{x^{-1}}^P$ with $w(0)=0$, and $B_i=\binom{P+i-1}{i}$. On one copy the finite row is the remainder of

$$
H_\infty+\sum_{b\in K} w(b-c)
\left(\sum_{0\le i<P} B_i u_{(b-c)^{-1}}^i(X-u_c)^i\right)H_b
\quad\bmod (X-u_c)^n .
$$

The last row is the negative of the quotient by $X^P$ of

$$
\sum_{b\in K}\left(\sum_{0\le i<P} B_i u_b^i X^{P-i}\right)H_b .
$$

The output change of coordinates is inverted and the resulting linear map is converted to a matrix. `canonical_finite` and `canonical_infinity` prove the row identities exactly. The weaker predicate `Untwisted.TaylorLaw` in [UntwistedBoundary.lean](../PaperLean/UntwistedBoundary.lean) asks for these identities modulo $p^2$ after multiplying both sides by two.

| Step in `lemma_local-divisors` | Formal result |
| --- | --- |
| Determine the surviving shifts in `equation_taydenominator` | [Denominator.lean](../PaperLean/Denominator.lean) proves $p^2\nmid B_i$ exactly when $q\mid i$ for $0<i<P$. At $i=qj$, division by $p$ gives the factor $1/j$ modulo $p$. [DenominatorSeries.lean](../PaperLean/DenominatorSeries.lean) sums this statement in both charts. |
| Compute the first two moments | [ConstantTerms.lean](../PaperLean/ConstantTerms.lean) gives the constant contributions $pg$ and $-pf$ on the lift $H_b=f+u_bg$. [RowMoments.lean](../PaperLean/RowMoments.lean) adds the corrections. |
| Take the Taylor remainder and the polynomial part | [FiniteRow.lean](../PaperLean/FiniteRow.lean), [InfinityRow.lean](../PaperLean/InfinityRow.lean) and [IntegralRows.lean](../PaperLean/IntegralRows.lean) perform these operations over $R$ and reduce the divided terms. |
| Split into layers | [RawShifts.lean](../PaperLean/RawShifts.lean) identifies the original polynomial sums with the reassembled shifts. `TaylorLaw.boundary_formula` and `TaylorLaw.expansion` give the formula on $\ker F$ and the associated input and output maps. |
| Prove injectivity | [Shifts.lean](../PaperLean/Shifts.lean), [Moments.lean](../PaperLean/Moments.lean) and [Graded.lean](../PaperLean/Graded.lean) prove the two layer formulas and their bijectivity. [Layers.lean](../PaperLean/Layers.lean) descends from the highest nonzero layer. [AppendixA.lean](../PaperLean/AppendixA.lean) applies the diagonalization theorem. |

### Returning to the original columns

[NegativeBinomial.lean](../PaperLean/NegativeBinomial.lean) proves the truncated power cancellation. [FiniteEntry.lean](../PaperLean/FiniteEntry.lean) compares the true reciprocal of $u_b-u_c$ with the chosen lift of the inverse after including the power and binomial factors. [InfinityEntry.lean](../PaperLean/InfinityEntry.lean) treats the reversed coefficients at infinity. Together with the column for $b=\infty$, these give `LocalMatrix.T_congr` modulo $p^2$ in [UntwistedMatrix.lean](../PaperLean/UntwistedMatrix.lean). Thus the diagonalization applies to the original entries of `equation_local`.

### Why the filtration works

[Residues.lean](../PaperLean/Residues.lean) implements the equivalence $f(X)=\sum_{i<q}X^i f_i(X^q)$. The length of the $i$-th layer is $\lfloor(n-1-i)/q\rfloor+1$. It equals $p$ for $i\le q-t$ and $p-1$ otherwise. The finite Taylor remainder can introduce terms of lower residue. [Filtration.lean](../PaperLean/Filtration.lean) proves that the difference from the expected graded remainder has only such terms. The corresponding formula at infinity is exact. This explains why testing the highest surviving residue works in both appendices.

## B.2. The quadratic calculation for $D=P$

### Constant pairing

[Character.lean](../PaperLean/Character.lean) starts with Mathlib's integer `legendreSym`. The theorem `Pairing.legendre_lift` lifts Euler's criterion to $\mathbb Z/p^2\mathbb Z$ by checking $0,1,-1$. If $a$ reduces to a nonzero $x$ and $\tau$ denotes the Teichmüller lift, `legendre_weight` proves

$$
\tau((x^d)^{-1})\,a^P=\chi(x).
$$

The row at infinity has coefficient $-\chi(-1)=(-1)^d$. The theorem `legendre_form` matches the character-weighted expression with the complete bilinear pairing, including the infinity terms.

[Pairing.lean](../PaperLean/Pairing.lean) defines the pairing modulo $p^2$. Its values on the lifted kernel and moment basis vectors are multiples of $p$. For $0\le k,j\le d$, `Pairing.divided_entry` computes the digit after division by $p$ as

$$
M_{kj} =
\begin{cases}
(-1)^k/\binom{d}{k} & k+j=d,\\
0 & k+j\ne d.
\end{cases}
$$

Scaling proves the support restriction. The first entry is $1$, and translation gives $(k+1)M_k+(d-k)M_{k+1}=0$ along the antidiagonal. The argument also proves independence of the chosen lifts.

### Finite shifts and the last row

[TwistedShifts.lean](../PaperLean/TwistedShifts.lean) evaluates the sums over $b$ and the shift exponent in each input column. [Quadratic.lean](../PaperLean/Quadratic.lean), [QuadraticMoments.lean](../PaperLean/QuadraticMoments.lean) and [QuadraticShort.lean](../PaperLean/QuadraticShort.lean) prove the partial fractions, the last moment and the full and shortened systems of `lemma_anti`.

The full polynomial identity for the low block appears in [OriginalMoments.lean](../PaperLean/OriginalMoments.lean). For each $v\in\ker\bar A$, `Twisted.PolynomialMoments` asks for one lift $x$ and a vector $y$ satisfying $Ax=py$. On every copy, the $k$-th output moment of $\bar y$ must be the sum of `polynomialColumn` applied to the $d+1$ input polynomials. Each summand uses the digit of the constant pairing, a finite Taylor remainder at $(X-c)^n$, and, for $k=d$, a quotient by $X^{pq}$.

`PolynomialMoments.comparison` proves the corresponding identity after splitting the polynomials. [TwistedBoundary.lean](../PaperLean/TwistedBoundary.lean) computes the highest layer, constructs `AppendixB.Expansion` and invokes [AppendixB.lean](../PaperLean/AppendixB.lean). In particular, the statement of `LocalResults.quadratic_smith` requires no initial value, recurrence or invertibility assumption on a separate matrix of constants.

### Proving all monomial identities

The intermediate comparison uses `Twisted.MonomialTests` from [MonomialTests.lean](../PaperLean/MonomialTests.lean). Given the reduced Taylor equations, let $M=A\bmod p^2$. There are $rn(d+1)$ input columns.

1. Choose a copy $\alpha$, an exponent $0\le i<n$ and a point degree $0\le j\le d$. Set $f_j=X^i$ on copy $\alpha$ and all other input polynomials to zero. Use the inverse of `Chart.kernel` to obtain $v$.
2. Represent each entry of $v$ by its least nonnegative residue and multiply by $M$. [MatrixDigit.lean](../PaperLean/MatrixDigit.lean) proves that the second base-$p$ digit of this product is the reduction of the divided integral output for that lift.
3. Read the moments on every output copy. The required answer for moment $k$ on copy $\alpha$ is `polynomialColumn q n d j k (X^i)`. All other copies must give zero.

[Monomials.lean](../PaperLean/Monomials.lean) proves linearity of the predicted polynomials and expands the input on the indicated basis. The observed digit is taken **before** applying the moment map. Only after applying that map does `measured_digit` identify the resulting polynomial with a linear function on kernel coordinates. The theorem `Twisted.monomial_iff` proves equivalence with the full `PolynomialMoments` condition in both directions.

[MonomialLifts.lean](../PaperLean/MonomialLifts.lean) constructs the lifts through the inverse source coordinates. [QuadraticRows.lean](../PaperLean/QuadraticRows.lean) and [QuadraticDigit.lean](../PaperLean/QuadraticDigit.lean) compute their moments. [TwistedReduction.lean](../PaperLean/TwistedReduction.lean) proves the reduced Taylor action, and [`Twisted.Weights.tests`](../PaperLean/TwistedTests.lean) proves all the monomial identities for the integral twisted Taylor matrix. [TwistedEntries.lean](../PaperLean/TwistedEntries.lean) and [QuadraticBlock.lean](../PaperLean/QuadraticBlock.lean) identify the reduction of $T^\chi$ modulo $p^2$ and transport the expansion to that block. The hypotheses of `Tchi_smith` contain only the numerical bounds and primality.

## A.4 and B.2. From the low block to the height

For $c_i=[X^i]\det(1-XU)$, [Area.lean](../PaperLean/Area.lean) defines `Truncation.Height U s h` by the two assertions that all nonzero coefficients satisfy $is-v_p(c_i)\le h$ and at least one attains equality. This is the finite-dimensional height at the integral radius exponent $s$.

### Basis and degrees

[Operator.lean](../PaperLean/Operator.lean) uses the original representatives and the signed action to define $U=B^{-1}\operatorname{diag}(p^{e_i})V$. The basis matrix $B$ has unit determinant. The predicate `Truncation.PolynomialAction` expresses each basis entry as a finite linear combination of coefficients of $(az+b)^j(cz+d)^{\kappa-j}$ with $p\mid c$. The coefficient can include a character factor or a sign. For [EquationValues.lean](../PaperLean/EquationValues.lean) the same two basis hypotheses refer to the unsigned matrix, and the input equation is $BU=\texttt{values}$.

Every low degree has $d_L$ indices. The index sets `J` and `H` describe the cutoff and higher degrees. The maps `m` and `l` give their copy and projective point, and `h` assigns the degree $n+1+h(i)$ to $i\in H$. [Multiplicity.lean](../PaperLean/Multiplicity.lean) proves the multiplicity formula. [ChangeBasis.lean](../PaperLean/ChangeBasis.lean) proves divisibility by $p^{s+1}$ across the cutoff if $s<p$ and $p^s\mid\kappa-(n-1)$. The weight hypotheses imply the required divisibility for $s=1$.

[CosetHeights.lean](../PaperLean/CosetHeights.lean) specializes these indices to the full range $0,\ldots,\kappa$. There are $(p+1)r(\kappa+1)$ indices. Here `cosetOperator` uses the integral representatives at level $L$ and an unsigned basis matrix $B$. With $\gcd(L,p)=1$ and the stated bounds and congruences on the weights, only `PolynomialAction` and the unit determinant of $B$ are needed. The examples in [`AppendixAudit.lean`](../scripts/AppendixAudit.lean) use $B=I$, $L=4$, $p=5$ and $a=r=1$. They specialize the two theorems to the entire degree range.

| Twist | $t$ | $\kappa$ | $n$ | Matrix size | Height |
| --- | --- | --- | --- | --- | --- |
| Trivial | $2$ | $2498$ | $24$ | $14994$ | $1752$ |
| Quadratic | $3$ | $1247$ | $23$ | $7488$ | $1564$ |

For these examples, `set_option synthInstance.maxSize 512` gives Lean enough room to infer the matrix instances on the nested sum and product index types. The option is local to the examples. Neither proof expands the determinant of the full matrix.

### Rows at the cutoff

[LocalHeights.lean](../PaperLean/LocalHeights.lean) first proves a comparison theorem. It takes `BasisData` and [`Agreement`](../PaperLean/Agreement.lean), which compares the entries of $V$ modulo $p^2$ through row degree $n+1$ and column degree $n$. This is enough to derive all the row tests in [Model.lean](../PaperLean/Model.lean). For the polynomial operator these comparisons follow from the weight and representative conditions.

- [ShiftEntry.lean](../PaperLean/ShiftEntry.lean) and [FirstShift.lean](../PaperLean/FirstShift.lean) reduce the rows of degrees $n,n+1$ on the low columns. Rows below $P$ vanish modulo $p$. For the rows reaching $P$ or $P+1$, [CutoffSums.lean](../PaperLean/CutoffSums.lean) proves the cancellations when $d+1<p-1$, using $d=1$ in the untwisted case.
- For $t=1$, [LocalSymmetry.lean](../PaperLean/LocalSymmetry.lean) identifies the transpose relation. The sign is $-1$ without a twist and $(-1)^d$ with the quadratic character.
- For $t\ge2$, [ResidueSupport.lean](../PaperLean/ResidueSupport.lean) controls the residues of the polynomials in the last low degree. The inverse of the connecting map preserves the bound on these residues. [TerminalEntries.lean](../PaperLean/TerminalEntries.lean) uses Vandermonde's identity to get a second factor of $p$ in the corresponding entries of the cutoff row. [TerminalRows.lean](../PaperLean/TerminalRows.lean) cancels one factor of $p$ and proves the required divisibility on the last columns of the row factorization for both twists.

The standalone lemma [`Truncation.local_determinant`](../PaperLean/LocalDeterminant.lean) accepts either condition on the cutoff blocks. It writes the normalized product as an integral matrix $N$ by proving $\mathcal M=N\operatorname{diag}(A,I)$ and $\det N\not\equiv0\bmod p$. Each integrality hypothesis involving $A^{-1}$ is expressed by a factorization over $\mathbb Z_p$.

`BasisData.model` obtains the integral row factorizations and unit subblocks. [Determinant.lean](../PaperLean/Determinant.lean) and [Gauss.lean](../PaperLean/Gauss.lean) compute the determinant after normalization. [Conclusions.lean](../PaperLean/Conclusions.lean) uses the row division in `equation_local-loss` and `equation_target` to return to the coefficients of $\det(1-XU)$.

For the explicit local entries with the identity change of basis, [FullHeights.lean](../PaperLean/FullHeights.lean) proves the height formulas directly. The example at $p=5$, $a=r=1$, $t=3$ in [AppendixAudit.lean](../scripts/AppendixAudit.lean) has $n=23$ and height $6\cdot23\cdot24/2-4\cdot23=1564$.

## B.3. The exceptional calculation at five

For $p=5$ and $d=3$ the strict bound $d+1<p-1$ fails. `Graded.exception_at_five` evaluates the two relevant sums to $-1$.

### What the executable checks

The two cases left to the reader in the proof of [Lemma B.3, equation (B.5)](https://arxiv.org/pdf/2612.46162v1#page=81) correspond to `fullCertificate` and `shortCertificate` in [FiveBase.lean](../PaperLean/FiveBase.lean). For a fresh computation run the [regeneration and comparison commands](Verification.md#regenerate-the-two-witnesses).

[CheckFive.lean](../CheckFive.lean) uses degree-major order with points $0,1,2,3,4,\infty$. For $D=250$ the Teichmüller representatives modulo $625$ are $0,1,182,443,624$. Working modulo $625$, the program constructs witnesses $B,Y_0$ and checks by direct substitution

$$
A_0 B=25I,\qquad
Y_0 A_0=R,\qquad
Y_0(125C)=125E,\qquad
Y_0(25H_0)=0.
$$

| $t$ | $n$ | Size of $A_0$ | Pivot counts for $1,5,25$ | Row entries | Column entries |
| --- | --- | --- | --- | --- | --- |
| 1 | 250 | 1500 | 1250, 0, 250 | 45,540 | 2,250,000 |
| 2 | 249 | 1494 | 1245, 4, 245 | 45,360 | 2,232,036 |

The two runs check 4,572,936 entries. Each dot product of reduced representatives is bounded by $1500\cdot624^2<2^{32}$. The executable constructs and checks its witnesses separately from the proof library. Run `lake exe checkFive --emit` to reproduce the witness data in `.lake/generated/`. The proof checker does not rely on the exit status of the executable.

### Proofs of the finite products

For a general rectangular product modulo $m$, [`Packed.checkProduct_sound`](../PaperLean/PackedMatrix.lean) packages the row checks and the bounds on carries.

[PackedData.lean](../PaperLean/PackedData.lean) expands the two generated files into literal rows. Its elaborator supplies data only. [Packed.lean](../PaperLean/Packed.lean) and [PackedArithmetic.lean](../PaperLean/PackedArithmetic.lean) pack digits in radix $2^{32}$. The proofs establish the required size bounds and the absence of carries, and recover each modular dot product from the corresponding digit. The lemmas `small_digit`, `compare_sound` and `row_product` allow different moduli and row lengths.

[FiveCheck.lean](../PaperLean/FiveCheck.lean) defines the scalar entry checks. [CheckRows.lean](../PaperLean/CheckRows.lean) splits them into batches for kernel evaluation in [VerifyOne.lean](../PaperLean/VerifyOne.lean) and [VerifyTwo.lean](../PaperLean/VerifyTwo.lean). [FiveIndex.lean](../PaperLean/FiveIndex.lean) and [FiveProducts.lean](../PaperLean/FiveProducts.lean) identify the indices, entries and four products with the mathematical blocks. [FiveBase.lean](../PaperLean/FiveBase.lean) provides the closed terms `fullCertificate` and `shortCertificate`.

### Lifting and reassembly

- [FiveSystems.lean](../PaperLean/FiveSystems.lean) defines the four degree-major blocks and the selector of the last twelve columns. `Five.System.entry_mod` proves the local coefficient formula modulo $625$, including the representative table and quadratic signs. `Five.System.Cert 1 1` and `Five.System.Cert 1 2` are the concrete types of the required witnesses.
- [FiveWeight.lean](../PaperLean/FiveWeight.lean) and [FiveOperator.lean](../PaperLean/FiveOperator.lean) prove that the polynomial action agrees with these entries through row $250\cdot5^a+5$ for $5^{a+7}\mid\kappa+t$, $\kappa+t\equiv2\bmod4$ and column degree at most $\kappa$. `signed_agreement` covers all four blocks when $n\le\kappa$. `crossing` proves the factor $625$ across the basis cutoff when $t\le2$.
- [Five.lean](../PaperLean/Five.lean) proves `Five.small` from the four identities in `equation_small`. [FiveLift.lean](../PaperLean/FiveLift.lean) lifts an integral instance to $25A^{-1}$ integral, $v_5(\det A)\le2\dim A$ and integral matrices satisfying $YA=R$, $YH=25Z$, $E-YC=5W$. `Five.System.large` applies this to the concrete blocks. `Five.System.copies` transports certificates to repeated blocks with the same reduction.
- [FivePowers.lean](../PaperLean/FivePowers.lean) and [FiveComponents.lean](../PaperLean/FiveComponents.lean) split polynomials into $\sum_{i<Q}X^i f_i(X^Q)$ over $\mathbb Z/625\mathbb Z$ for $Q=5^a$. They prove the denominator and division formulas, the geometric numerator for the extra column and the finite completion formula. The components have length $250$, except for the last component at $t=2$, which has length $249$. For $a\ge4$ the terminal support forces zero in the short component and support in the last degree of each full component. The library also extracts the five omitted coefficients in the finite and infinity charts.
- [FiveAssembly.lean](../PaperLean/FiveAssembly.lean) and [FiveReassembly.lean](../PaperLean/FiveReassembly.lean) assemble the two sizes into a direct sum. The support of the completion matrix $U$ implies $UY_0U=0$ and gives the inverse of $I-UY_0$. `Five.System.Reassembly` specifies two pairs of inverse coordinate maps and the five matrix identities for the low block, extra column, omitted rows, corner and terminal columns. Given those data and the two finite certificates, `Reassembly.certificate` constructs the large certificate. `Reassembly.signed_large` applies it to the signed polynomial blocks.
- [FiveInterleave.lean](../PaperLean/FiveInterleave.lean), [FiveCharts.lean](../PaperLean/FiveCharts.lean) and [FiveVariables.lean](../PaperLean/FiveVariables.lean) build the coordinate equivalences and prove the substitution formulas in both charts. [FiveColumns.lean](../PaperLean/FiveColumns.lean), [FiveNumerators.lean](../PaperLean/FiveNumerators.lean) and [FiveResponse.lean](../PaperLean/FiveResponse.lean) identify the polynomial response to an arbitrary input, including the extra column.
- [FiveCompletion.lean](../PaperLean/FiveCompletion.lean) isolates the first omitted finite coefficient of the short component. [FiveOutput.lean](../PaperLean/FiveOutput.lean) reconstructs the retained degrees and all five omitted degrees. [FiveBlockAction.lean](../PaperLean/FiveBlockAction.lean) and [FiveTerminal.lean](../PaperLean/FiveTerminal.lean) prove the five matrix identities and construct `reassembly`. [FiveLarge.lean](../PaperLean/FiveLarge.lean) combines these identities with the two base certificates. In particular `Five.System.five_large` proves the large-block lemma for every required cutoff.

[FivePrecision.lean](../PaperLean/FivePrecision.lean) also gives the residues of $25A^{-1}$ and the omitted rows $Y$ modulo $25$. It applies [PadicWitness.lean](../PaperLean/PadicWitness.lean), which lifts a scaled inverse and simultaneous row identities at arbitrary prime-power precision.

### The final determinant

The row of degree $n$ in $\mathcal M_{n+1}$ can have a denominator. [FiveFactors.lean](../PaperLean/FiveFactors.lean) removes only $5^n$ in all high rows. Write $M$ for this integral pencil and $H$ for the diagonal matrix with entry $1$ in degree $n$ and $5$ in higher degrees. The proof constructs integral matrices $Y,N$ with

$$
M\operatorname{diag}(I,H)=
\begin{pmatrix}I&0\\Y&5H\end{pmatrix}N\operatorname{diag}(A,I).
$$

[FiveRows.lean](../PaperLean/FiveRows.lean) uses the lifted rows in the first five high degrees and the scaled inverse in every later row. [FiveScale.lean](../PaperLean/FiveScale.lean) proves that the conjugated high block of the basis change is integral and has unit determinant. [FiveReduction.lean](../PaperLean/FiveReduction.lean) proves $\det N$ is nonzero modulo $5$. Taking determinants recovers the missing factor of $5$ per high row. [FiveHeight.lean](../PaperLean/FiveHeight.lean) gives the exact height at $s=n+1$.

[FiveCopies.lean](../PaperLean/FiveCopies.lean) restricts the full operator to the certified window of rows and columns. [FiveCoset.lean](../PaperLean/FiveCoset.lean) then proves `coset_exceptional` for all degrees $0,\ldots,\kappa$, any $r$, $L$ coprime to $5$, $a\ge4$, $t=1,2$, $5^{a+7}\mid\kappa+t$, $\kappa+t\equiv2\bmod4$, and an integral polynomial change of basis with unit determinant. The theorem concludes

$$
\mathcal H_U(n+1)=6r\sum_{j<n}(n+1-j)-\ell,\qquad 0\le\ell\le12rn.
$$

## From matrices to modular symbols

[SymbolHeights.lean](../PaperLean/SymbolHeights.lean) applies all three finite formulas to the same operator. [FreeFrame.lean](../PaperLean/FreeFrame.lean) supplies the divisor basis at level $L$. [AppendixSymbols.lean](../PaperLean/AppendixSymbols.lean) then uses the actual field-valued characteristic series. The [symbol guide](Symbols.md) covers the change of weight, both limiting statements and the three comparison interfaces for cusp forms.

For the build and audit commands, see the [README](../README.md).
