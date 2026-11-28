# A strict improvement to the fixed-\(h\) greedy \(B_h\) coefficient

Private research draft. Fable independently checked the general proof and the strengthened slot count in Orca. The release status is recorded in STATUS.md.

## Statement and published bounds

A \(B_h\) set has distinct sums of unordered \(h\)-multisets, allowing repetitions. Let \(g_0=0\). For \(n\ge0\), let \(g_{n+1}\) be the least integer exceeding \(g_n\) which preserves this property on insertion. These are O'Bryant's \(\gamma_n(h)\), with \(n\) counting the positive marks. The construction continues because any integer greater than \(h g_n\) is legal. Indeed, any equality using different numbers of the new term would require a positive multiple of it to equal a difference of two old sums, each of at most \(h\) terms. If the new numbers match, cancellation and padding with zeros reduces to uniqueness in the old set.

O'Bryant, *Bounds for Greedy \(B_h\)-Sets*, EJC **32** (2025), #P2.39, §2 following Lemma 5, gives the following fixed-\(h\) bounds as \(n\to\infty\).
\[
 \frac{1}{h}\left(\binom{n+h}{h}-1\right)\le g_n
 \le \frac{n^{2h-1}}{h!(h-1)!}+O_h(n^{2h-2}).
\]
The two sample upper polynomials are \((n^3+n)/2\) for \(h=2\) and \(n^5/12+5n^4/12+3n^3/4+13n^2/12+2n/3\) for \(h=3\). The paper's main refinements concern fixed \(n\) with \(h\to\infty\). The classical fixed-\(h\) bound is also discussed by Cilleruelo. For \(h=2\), Jia's sharper \(n^3/6+O(n^2)\) and our Lean-verified improvement already supersede the bound printed by O'Bryant. [O'Bryant, pp. 3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p39/pdf/) · [Cilleruelo](https://arxiv.org/abs/1601.00928) · [Jia abstract](https://qfsf.cbpt.cnki.net/portal/journal/portal/client/paper/983ed88fd78ccdbc33c690df6ff1c7fe) · [Published Sidon baseline](https://github.com/Govindest/erdos-340-cubic-bound/releases/tag/baseline-v1)

**Theorem.** For each fixed integer \(h\ge3\), set \(d=2h-1\). Then
\[
 g_n\le \frac{1-(h+1)2^{\,1-3h}}{(h-2)!(h+1)!}\,n^d+O_h(n^{d-1}).
\]
The coefficient is strictly below both the published fixed-\(h\) bound above and the intervening ballot bound. For \(h=2\), the published Lean result gives \(\limsup g_n/n^3<(1-1/200000)/6\). To match conventions, adding 1 to the nonnegative sequence gives the positive-start Mian–Chowla sequence, so \(g_n=a_{n+1}-1\) for \(h=2\).

## 1. Witnesses at rejection time

For any skipped integer \(0<x\le g_n\) use the prefix before the scan reaches \(x\). The failed insertion gives a collision between different \(h\)-multisets. Cancel the common copies of \(x\), and pad both sides with equally many zeros. The multiplicities of \(x\) must differ. If they were equal, cancellation and padding would leave an old collision. Hence
\[
 r x=\sum_{\ell=1}^h g_{j_\ell}-\sum_{\ell=1}^{h-r}g_{i_\ell},
 \qquad 1\le r\le h,
\]
with all the old marks strictly less than \(x\).

For \(r\ge2\), choosing the old indices, with repetitions permitted, gives at most \(O_h(n^{2h-2})\) slots in total. Each slot determines at most one integer \(x\). For \(r=1\), slots with rank 0 or with a repeated rank anywhere in the \(d\) signed entries also number \(O_h(n^{d-1})\). To see this, consider the labeled entries and fix one zero entry or one equal pair of entries, leaving at most \(d-1\) free ranks. The remaining leading slots have \(d\) distinct positive ranks. The error bounds are uniform over subintervals of possible witness values.

## 2. The ballot bound

Fix \(d\) increasing ranks \(s_1<\cdots<s_d\). Write the sign word \(\sigma_1,\ldots,\sigma_d\) with \(h\) plus signs and \(h-1\) minus signs and let \(S_j=\sum_{i=1}^j\sigma_i\). Since \(S_d=1\), summation by parts gives
\[
 \sum_{i=1}^d \sigma_i g_{s_i}
 = g_{s_d}-\sum_{j=1}^{d-1} S_j (g_{s_{j+1}}-g_{s_j}).
\]
A forward witness must exceed \(g_{s_d}\). Thus its word must have a negative prefix. Reflecting the signs up to the first prefix of height \(-1\) is a bijection to all words with \(h+1\) plus signs and \(h-2\) minus signs. Its inverse reflects up to the first prefix of height \(+1\), which exists because the new terminal height is \(3\). Consequently the exact number of potentially eligible words is
\[
 T_h=\binom{2h-1}{h-2}.
\]
This ballot coefficient is Fable's prior finding in the private MathLab collaboration. The reflection argument here is an alternative to Fable's split according to the sign of the largest rank. The full leading slot count is
\[
 T_h\binom nd=C_h n^d+O_h(n^{d-1}),\qquad C_h=\frac1{(h-2)!(h+1)!}.
\]
Each slot can cover one skipped integer. There are exactly \(g_n-n\) skipped integers in \([1,g_n]\). Including the lower-order slots proves \(g_n\le C_h n^d+O_h(n^{d-1})\).

For formalization one can also append one minus sign to a word with every prefix nonnegative. This bijects the discarded words with Dyck words of semilength \(h\), since each nonempty Dyck word ends with a minus sign. Mathlib already supplies the Dyck cardinality theorem.

## 3. A suffix inequality

For \(0\le r\le n\), any leading witness using only ranks at most \(r\) has value at most \(h g_r\). Count the skipped integers above \(h g_r\) using the remaining leading slots and all lower-order slots. The interval contains at most \(n\) accepted terms. Even if the interval is empty, the resulting inequality is
\[
 h g_r\ge g_n-C_h(n^d-r^d)-O_h(n^{d-1}).
\]
The error term is uniform in \(r\), because the difference of exact binomial counts is \(T_h(\binom nd-\binom rd)\). This step uses coverage by the actual greedy history.

## 4. A positive-density box of impossible slots

Set (q=lfloor n/4
floor) and (r=lfloor n/2
floor). Write (B(n)=T_hinom nd) and let (E(n)=K_h(n+1)^{d-1}) bound the accepted marks and exceptional slots. If (g_rle (h-1)g_q), the exact suffix and prefix counts give
[
 g_n le B(n)-B(r)+E(n)+h(h-1)ig(B(q)+E(q)ig).
]
The leading coefficient of this expression is (C_h(1-2^{-d}+h(h-1)4^{-d})).

Otherwise (g_r>(h-1)g_q). Choose (h) distinct ranks from ([1,q]) and (h-1) from ((r,n]). Give the least early rank a minus sign and all other early ranks plus signs. Choose any one of the (h-1) late ranks to receive a plus sign, and give the remaining late ranks minus signs. Every such word starts with a minus. At least one late minus exists since (hge3). Its mark exceeds (g_r) and hence exceeds the sum of the (h-1) early positive marks. The signed value is therefore less than the late positive mark, so this slot cannot be a forward witness. The ordered support and its word recover the early set, the late set, and the chosen late plus. This proves the exact count
[
 D(n)=(h-1)inom{q}{h}inom{n-r}{h-1}
     =D_h n^d+O_h(n^{d-1}),qquad
 D_h=rac{(h-1)4^{-h}2^{-(h-1)}}{h!(h-1)!}.
]
The covering bound in this case is (g_n+D(n)le B(n)+E(n)).

For the comparison, (h(h-1)<2^{d-2}) follows by induction from (6<8) at (h=3). The left side at most doubles at each increment, and the right side quadruples. Thus the low case removes more than ((3/4)C_h2^{-d}) from the ballot coefficient. The ratio (D_h/C_h=(h+1)2^{1-3h}) is at most (2^{-d-1}) by (h+1le 2^{h-1}), which follows by induction from equality at (h=3). Thus even at (h=3) the low case is strictly stronger than (C_h-D_h). The maximum gives (g_nle(C_h-D_h)n^d+O_h(n^{d-1})) and (D_h>0) for every fixed (hge3). In particular the (h=3) coefficient is (21/512).

The floor and remainder estimates are uniform in the scan endpoint. For each fixed (kge1), (inom{m}{k}) agrees with a polynomial of leading term (m^k/k!) for all nonnegative integers (m), including (m<k). The lower terms are bounded by (O_k((m+1)^{k-1})). Also, replacing (m=lfloor un
floor) or (lceil un
ceil) by (un) in (m^k) changes it by (O_k((n+1)^{k-1})) for (0le ule1), by factoring the difference of the powers. This applies to (q,r,n-r). The product in (D(n)) then has remainder (O_h((n+1)^{d-1})). The relative saving is explicit for all (h) and depends on (h).

## 5. A rank-dependent cap from the shared overshoot budget

An additional estimate generalizes the cap used in the published \(h=2\) proof. For \(0\le \ell<r\le n\), take the \(h-1\) negative ranks from \([1,\ell]\) and the \(h\) positive ranks from \([r,n]\), with distinct ranks. The signed value exceeds its largest positive mark, since each of the remaining positives exceeds every negative. If \(h g_r>g_n+(h-1)g_\ell\), each such slot also exceeds \(g_n\), so
\[
 g_n+\binom{\ell}{h-1}\binom{n-r+1}{h}
 \le C_h n^d+O_h(n^{d-1}).
\]
The displayed count and the discarded non-forward box count can be charged to the same deficit whenever both arguments apply, because the non-forward slots have value at most their largest mark and the overshoots exceed \(g_n\). To combine several overshoot boxes, count their union or use disjoint subsets.

For a subsequence with \(g_n/(C_h n^d)\to\lambda>0\), let \(0<p<t<1\). Take \(\ell=\lfloor pn\rfloor\), \(r=\lfloor tn\rfloor\). If
\[
 \frac{p^{h-1}(1-t)^h}{(h-1)!h!}>C_h(1-\lambda),
\]
then the overshoot budget forces \(h g_r\le g_n+(h-1)g_\ell\) eventually along the subsequence. The ballot upper envelope yields the cap
\[
 \limsup \frac{g_{\lfloor tn\rfloor}}{g_n}
 \le \frac1h\left(1+\frac{(h-1)p^d}{\lambda}\right)
\]
along that subsequence. In particular, hypothetical exact ballot saturation would give an interior cap \(1/h\) by taking \(p\) to zero for each fixed \(t\). The proof for \(h\ge3\) instead obtains a symbolic saving directly from the non-forward box.

## Registration and review

Left to Solve has an unformalized paper entry for O'Bryant's different fixed-rank problem, whose proposed fifth-term asymptotic varies \(h\). Its Lean declaration field is empty. The fixed-\(h\) theorem above has no matching target found in the catalogue. Erdős #340 is the Sidon exponent question. This proof is a private independent research artifact pending release authorization. [O'Bryant catalogue brief](https://lefttosolve.com/p/arxiv-2312.10910/agent.txt) · [Erdős #340 brief](https://lefttosolve.com/p/Erdos340.erdos_340/agent.txt)
