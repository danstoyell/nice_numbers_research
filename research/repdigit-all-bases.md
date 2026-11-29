# No repdigit is nice in any base

**Theorem.** Let $b\ge2$, $L\ge1$ and $1\le a<b$ be integers. For $n=a(b^L-1)/(b-1)$, the ordinary base-$b$ representations of $n^2$ and $n^3$ cannot together use every digit exactly once.

This computer-assisted proof completes the earlier [even-base](repdigit-composite-bases.md) and [odd-base](repdigit-odd-bases.md) reductions. The finite computation uses Python integers and exact rational arithmetic. Run `python3 scripts/repdigit_all_bases.py` from the repository root to regenerate the results. [Proof checker](../scripts/repdigit_all_bases.py) · [Output](../results/repdigit-all-bases.json)

For an example of the collision that completes a previously outstanding case, take $b\equiv1780\pmod{4050}$, $b>2000$, $L=b/5$, and $a=(b-1)/3-5$. Write $s=(118(b-1)+3)/675$. The digit at position $s-1$ of the square and position $L-1$ of the cube is $(25b+77)/27$, counting from the units end starting at zero. At $b=5830$ these are positions 1018 and 1165, and both digits are 5401. The proof below explains how to certify such positions throughout an arithmetic progression.

## Reduction to ten fractions

Write $m=b-1$. Since $b^{L-1}\le n<b^L$, the total digit count is between $5L-3$ and $5L$. Thus $b\not\equiv1\pmod5$, the root length is uniquely determined, and $d=5L-m$ belongs to $\{1,2,3,4\}$. The sum of the output digits gives, with $x=aL$,

$$
x^2(x+1)\equiv b(b-1)/2\pmod m.
$$

In particular $b\equiv3\pmod4$ is impossible by parity. The checker runs direct arithmetic on all 7,287 repdigits surviving these filters through base 2000.

For larger bases put $g=\gcd(a^2,m)$ and $D=m/\gcd(a,m)$. The bottom $L$ positions of the square come from the congruence $D^2 n^2\equiv (a/\gcd(a,m))^2\pmod{b^L}$. The integer on the right occupies at most two digits. In the remaining positions, long division reads successive digits from carry states related by multiplication by $b$ modulo $D^2$. Their period divides the multiplicative order, with period one for $D=1$. Since $D\mid m$, the identity $(1+m)^t\equiv1+tm\pmod{D^2}$ gives order $D^2/\gcd(m,D^2)=m/g$. A square with distinct digits therefore requires $L-2\le m/g$. This implies $g\le5$ for $b>2000$. The value 5 is impossible since $5\nmid m$. If $m$ is odd then $g$ is odd. Otherwise $4\mid m$, so even $a$ gives $4\mid g$. In all cases $g\in\{1,3,4\}$. [Carry argument in full](constructions.md)

Let $H=\gcd(x^2,m)$. For even $b$, division of the digit-sum congruence by $H$ gives $x+1\equiv0\pmod{m/H}$. For odd $b$ one needs $H\mid m/2$. Modulo the even integer $m/H$, the inverse of $x^2/H$ is odd, and multiplying half the modulus by an odd number preserves it. Thus $x+1\equiv m/(2H)\pmod{m/H}$. Multiplying by 5 and using $5x=a(m+d)$ gives

$$
  2H(ad+5)=k m,\qquad k>0,\qquad k\equiv b\pmod2.
$$

Here $H\le g\gcd(L,m)^2\le4\gcd(L,d)^2$. In particular $a/b\ge (b-1-10H)/(2Hdb)$. For $b\ge10^6$ this lower bound exceeds $1/65,1/217,1/1024$ for $d=2,3,4$, respectively. Since $n/b^L\ge a/b$, these bounds make the two powers too long. For $d=2$ both have full length. For $d=3$ the square has full length and the cube has at least $3L-1$ digits. For $d=4$ the cube has at least $3L-1$ digits and the square has at least $2L-1$.

For $2000<b<10^6$ and $d=2,3,4$, the same length argument requires $a^3<b^2, a^2<b, a^3<b$, respectively. Enumerating $H,k$ in the displayed equation under the appropriate bound leaves 299, 24 and 2 cases. All fail a direct check.

This leaves $d=1$, hence $L=b/5$, $\gcd(L,m)=1$, and $H=g$. We have $a=r m-5$ with $r=k/(2g)$. Since $a\le m$ and $10g<m$, $1\le k\le2g$. The possible reduced values of $r=p/q$ are

$$
  1,\quad 1/2,\quad 1/3,2/3,\quad 1/6,5/6,\quad 1/8,3/8,5/8,7/8.
$$

For $r=1$ the second square digit from the right and the second cube digit from the left both equal 60 for $b\ge125$. This follows by reducing the square modulo $b^2$ and expanding $b^2(1-5/m)^3$. [Digit-60 identity and error bound](repdigits.md)

## Computing a cube digit throughout a progression

Fix $r=p/q$ and work on a class $b=B\pmod M$ with $M=\operatorname{lcm}(25q^4,20)$. Keep multiples of 5 satisfying $q\mid m$, the base parity restriction, and the necessary condition that $2pg/q$ is integral and has the parity of $b$. This filter is constant on the class. Indeed $qa=pm-5q$ gives $g\mid25q^2$, hence $g\mid q^2$. Thus $m\bmod q^2$ and $a\bmod q^2$ determine $g$, and both repeat modulo $M$.

Below position $L$, the cube agrees modulo $b^L$ with $-(r+5/(1-b))^3$, using inverses of the denominators. Set $D=q^3$. After multiplying by $D$, the coefficient of $b^j$ in this expansion is

$$
 C_j=-p^3[ j=0 ]-15p^2q-75pq^2(j+1)-125D\binom{j+2}{2}.
$$

Start with carry zero. At each position put $v=C_j+\text{carry}$, and choose $1\le u\le D$ such that $v+uB\equiv0\pmod D$. The digit is $(ub+v)/D$ and the next carry is $-u$. All $v$ are negative. Once $b\ge\lceil-v/u\rceil$ at every step through $j$, each calculated digit lies in $[0,b)$. This proves the formula by induction. The checker tries the first fifty positions.

Two cases use digits at the far end of the same low block. For $k=L$ or $L-2$, let

$$
 P=(r-5/m)^3\left(1-km+\tbinom{k+1}{2}m^2\right).
$$

The cube digit at units index $k-1$ is $\lfloor b\{P\}\rfloor$, where braces denote fractional part. To see this, multiply the congruence $m^3 n^3\equiv-a^3\pmod{b^k}$ by the modular inverse of $b^k$ on the $m^3$ side. Explicitly, the normalized low block is $\{P\}-a^3/(m^3b^k)$, since $b^{-k}\equiv1-km+\binom{k+1}{2}m^2\pmod{m^3}$. Both $\{P\}$ and $b\{P\}$ are nonintegral with denominator dividing $m^3$ as $0<a<m$. For $k\ge5$ the correction after scaling by $b$ is less than $1/m^3$.

The checker substitutes $k=(m+1)/5-h$ with $h=0,2$ into $P$. The result is $R(m)+H_1/m+H_2/m^2+H_3/m^3$ with $R$ a polynomial. Its coefficient denominators divide $M$ in each use, making $F=\{R(B-1)\}$ constant. Two rational bounds at $m=2000$ verify the floors for every larger $m$. First bound the absolute tail by $\sum|H_i|/m^i<\min(F,1-F)$. After multiplying by $b=m+1$, bound the new tail with coefficients $H_1+H_2,H_2+H_3,H_3$ by the distance of $BF+H_1$ to the nearest integer. The resulting digit is $bF+\lfloor BF+H_1\rfloor-BF$. For $r=1/2$, the two choices of $h$ give identical digits on every admissible class. For $r=1/3$, $h=0$ supplies the digit in the opening example.

## Finding the same digit in the square

Let $4\le s\le L-5$. Use $\sigma=-1$ for the square digit at units index $s-1$, or $\sigma=1$ for the digit at units index $2L-1-s$. In either case the digit equals

$$
 \left\lfloor b\left\{F+\frac{25s-\sigma10r}{m}+\frac{\sigma25}{m^2}\right\}\right\rfloor,
 \qquad F=\{\sigma r^2+s(r^2m-10r)\}.
$$

For the low digit use $-a^2 b^{-s}/m^2$ modulo one. For the high digit use $a^2 b^s/m^2$. Reducing $b^{\pm s}$ modulo $m^2$ gives $1\pm sm$, and expanding $a=rm-5$ gives the displayed formula. The low-end correction after scaling has size at most $b^{1-s}$. Replacing $(n/b^L)^2$ by $(a/m)^2$ at the high end changes the scaled value by less than $2b^{s+1-L}$. Both are below $1/m^2$. The rational endpoints are nonintegral since $0<a<m$ and $\gcd(b,m)=1$.

Here is the finite certificate search for a target cube digit $(ub+v)/D$. Fix $s\bmod q$. Then $f=DF$ is a constant integer on the class since $q\mid m$. For an integer $w$ try $K=wD+u-f$ in $[0,5D]$. Take

$$
 s=s_0+\frac{K}{25D}(b-B),\quad c=-\sigma10rD,\quad e=\sigma25D,\quad T=25Ds+c-Km.
$$

The step in $s$ is an integer multiple of $q$ because $25Dq\mid M$. Both $T$ and $s\bmod q$ stay fixed. At $b=B$, choose the least integral $s_0$ giving $T\ge v$, require the specified residue and $T\le v+D$. Substituting into the square formula gives the desired digit whenever

$$
 0\le T-v+\frac{T+e}{m}+\frac{e}{m^2}<D.
$$

Indeed, after removing $w$ inside the braces, multiplying by $bD$ gives $ub+T+(T+e)/m+e/m^2$. The cube digit is already in range. If the displayed inequality holds, the square floor is therefore in the same unit interval. The checker bounds the final two terms in modulus by one when $b\ge |T+e|+|e|+2$. At either equality endpoint $T=v$ or $T=v+D$, the first nonzero term determines the side. The remaining inequalities $4\le s\le L-5$ are linear in $b$, including the slope-zero cases. This yields an explicit threshold for every certificate.

## Finite verification

| Fraction | Classes checked | Modulus | Direct checks above 2000 below the class threshold |
|---|---:|---:|---:|
| 1 | 10 | 100 | 0 |
| 1/2 | 20 | 400 | 0 |
| 1/3 | 90 | 8,100 | 185 |
| 2/3 | 90 | 8,100 | 264 |
| 1/6 | 180 | 32,400 | 1,283 |
| 5/6 | 180 | 32,400 | 1,597 |
| 1/8 | 640 | 102,400 | 4,706 |
| 3/8 | 640 | 102,400 | 5,410 |
| 5/8 | 640 | 102,400 | 6,103 |
| 7/8 | 640 | 102,400 | 6,119 |

Every class has a certificate. The direct checks of the 25,667 gaps propagate ordinary multiplication carries. At units index $j<L$, the raw square and cube coefficients are $a^2(j+1)$ and $a^3\binom{j+2}{2}$. Each repeated digit rejects that root. If the low block is exhausted, the full ordinary powers decide the result. This completes the finite part of the proof.

As a check on indices and carry signs, the script independently extracts both certified digits for the first covered base of every class and again 1,000,003 periods later. It uses the binomial expansion of $(b^L-1)^e$ and modular exponentiation. The inequalities above establish coverage between these checks and beyond them.
