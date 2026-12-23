# Summing the sparse frequencies

Let \(Q=\lfloor e^{Cb}\rfloor\) for any fixed \(C\ge1\). Use the notation of Section 12. Here is the counting argument in the Lean version, which avoids classifying the pairs by their exact support sizes.

At a fixed common reference \(q=a/(b-1)\), center each phase by subtracting \(q\) and rounding to the nearest integer, keeping the residue \(\gamma_i\) in \([-1/2,1/2)\). Charge a position if \(b|\gamma_i|\ge 1/2\). Write \(k(q)\) for the total charge on the two words. The signed symbol \(d_i=\operatorname{round}(b\gamma_i)\) lies in \([-b,b]\) and is zero off the charged positions. The recurrence is \(\gamma_{i+1}=b\gamma_i-d_i\). Allowing a charged position to have zero symbol resolves the tie at the endpoint.

For \(b^\ell>Q^2\), the \(\ell\) symbols starting at any fixed position identify the reduced fraction. Indeed identical symbols multiply the difference in the two starting residues by \(b^\ell\). The absolute difference at the end is at most one. Any nonzero difference at the start is at least \(Q^{-2}\), because the reference cancels. Equality modulo one after shifting determines the original frequency by coprimality of the denominators with \(b\).

Use the same \(J\) disjoint blocks of length \(\ell\) in both words. Let \(c_j\) count nonzero symbols in the two matching blocks at index \(j\). For \(0<\tau\le 1\),
\[
 \tau^{k(q)}\le \sum_{j=1}^J(\tau^J)^{c_j},
\]
since \(J\min_j c_j\le k(q)\). At any one index the pair of signed strings identifies the pair of frequencies, and the zero pair of strings is attained on the diagonal at \((q,q)\). Summing over the other pairs and enlarging to all possible strings gives
\[
 \sum_{r\notin\Delta}\tau^{k_r(q)}
 \le J\left[(1+(2b+1)\tau^J)^{2\ell}-1\right].
\]
Here the sum is restricted to the two copies of the frequency set. By the sparse transposition estimate, a pair with sufficiently few charges at some reference contributes at most \(\tau^{k(q)-2}\) times the total number of token orders. Summing also over the \(b-1\) references is harmless.

Explicitly, take \(A=4(C+1)\), \(D=20(A+1)\), \(\tau=e^{-5D}\), \(J=\lceil(\log b)/D\rceil\), and \(\ell=\lceil Ab/\log b\rceil\). Then \(10J\ell\le b\), \((Q+1)^4\le b^\ell\), and \(b^5\tau^J\le1\) eventually. The inequality \((1+x)^r-1\le2rx\) for \(x\ge0\), \(rx\le1/2\), shows that the sparse contribution divided by the number of orders is at most \(1/2\) eventually. The dense estimate gives another \(1/2\). Thus the total absolute error after normalizing by the number of orders is at most one. Relative to the \(b-1\) main terms the bound is at most \(1/(b-1)\).

The proof is in Decode, SignedBlocks, BlockSeries, SparseSeries, SparsePrice, ChooseBlocks, MixConstants, MixBoth and MixingTheorem. The dense estimate uses the same cutoff \(\ell\), and its two reserved blocks each take \(\ell\) consecutive places from each word. The stronger rate for every exponent in the original manuscript is unnecessary for this implication.
