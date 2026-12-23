# A proof of the contour bound by successive Cauchy estimates

For a polynomial in $n$ complex variables let $\nu$ be a target inventory
with at most four entries different from one. Let $U$ be a finite set of
vectors including zero such that
$$
  \sum_i |u_i|\le n,\qquad \sum_i |u_i|^2\le Rn\quad (u\in U).
$$
Write $H(z)=\max_{u\in U}n^{-1}\sum_i\operatorname{Re}(z_i u_i)$.
Suppose on $|z_i|\le K$ we have
$$
  |P(z)|\le A(H(z)+r)^n+B,
  \qquad A,B,r\ge 0,\quad K\ge 1.
$$
We prove that for every $\epsilon>0$, choosing $K,r>0$ in terms of
$\epsilon$ alone, then $n$ sufficiently large and $\log |U|/n$
sufficiently small in terms of $R$ and $\epsilon$, we have
$$
  |[z^\nu]P|\le(A+B)e^{(-1+\epsilon)n}.
$$
The same proof uses any $H(z)\ge0$ witnessed by a member of $U$ with
correlation at least $nH(z)$. For a hypothesis on an open polydisc,
take the radius of that polydisc strictly larger than the extraction radius.

## The potential

Fix $l>0$ and, for a single complex variable, put
$$
  g(z,u)=\operatorname{Re}(zu)-|u|,\qquad
  q(z,u)=l g(z,u)-2l^2(K+1)^2 |u|^2.
$$
For a set $S$ of variable indices define
$$
  V_S(z)=l^{-1}\log\sum_{u\in U}\exp\Big(\sum_{i\in S}q(z_i,u_i)\Big).
$$
For $i\notin S$, with all variables of $S$ fixed, there exists $F\in\mathbb C$
such that simultaneously for all $|z_i|\le K$,
$$
  V_{S\cup\{i\}}\le V_S + g(z_i,F).
$$
To see this, first observe that $|x|\le t$ implies
$$
  e^{x-2t^2}\le 1+\frac{x}{1+t}.
$$
Indeed the logarithm of the right hand side is at least $x/(1+t+x)$,
by $\log a\ge 1-1/a$. The difference $x-x/(1+t+x)$ is at most $2t^2$
since $0\le t+x\le2t$ and $1+t+x\ge1$. Apply this with
$x=l g(z_i,u_i)$ and $t=l(K+1)|u_i|$. Let $p_u$ be the normalized
positive weights in $V_S$ and take
$$
  F=\sum_u p_u\frac{u_i}{1+l(K+1)|u_i|}.
$$
The ratio of the sums inside the two logarithms is at most
$1+l g(z_i,F)$ by the triangle inequality. This gives the desired bound.
Also $q(z_i,u_i)\le1$ by the quadratic penalty, so
$V_{S\cup\{i\}}\le V_S+1/l$.

## One variable at a time

Given $|P|\le C e^{V_{S\cup\{i\}}}$, extract the linear coefficient in
$z_i$ after multiplying by
$$
  (1+z_i F)e^{-z_i F}.
$$
The multiplier has constant term one and zero linear term. On $|z_i|=K$
its modulus divided by $K$ is at most
$$
  (K^{-1}+|F|)e^{-\operatorname{Re}(z_i F)}
  \le e^{K^{-1}-1-g(z_i,F)}.
$$
Cauchy's estimate therefore bounds the coefficient by
$C e^{V_S+K^{-1}-1}$. For an exceptional power use ordinary Cauchy
extraction with $K^{-\nu_i}\le1$, obtaining $C e^{V_S+1/l}$.
The slope can depend on the variables of $S$, as the function remaining
after extraction is exactly the corresponding polynomial coefficient.
No multidimensional change of variables or limiting contour is needed.

## Accounting

For the full variable set, zero membership gives $V\ge0$.
The witness for $H$ gives $V\ge n(H-1)-2l(K+1)^2Rn$. Thus
$|P|\le C e^V$ with
$$
  C=Ae^{(r+2l(K+1)^2 R)n}+B
$$
by $H+r\le e^{H+r-1}$. At the end $V_\varnothing=\log |U|/l$.
If there are $m\le4$ exceptions, the total bound is at most
$$
  (A+B)\exp\big((-1+r+2l(K+1)^2R+K^{-1})n+
       \log|U|/l+(1+1/l)m\big).
$$
Choose $t=\epsilon/5$, $K=1+1/t$, $r=\min(1,t)$, then
$l=t/(1+2(K+1)^2R)$. It suffices to have
$\log|U|\le tl n$ and $4(1+1/l)\le tn$.

## Application to the digit discrepancy

Use $n=b$ at both inventories. Every label can vary in the same disc,
so the mask approximation can use the entire alphabet and the modified
inventory requires no separate perturbation argument. With
$\epsilon=c/8$, $A=e^{-3cb/4}$ and $B=e^{-100b}$ the bound is at most
$e^{-(1+c/3)b}$ eventually. The normalized discrepancy evaluated on
the indicator of the inventory is precisely this coefficient. The
conversion to the unnormalized test contributes the cardinality of the
sieve set and a factor at most four.

# Constructing the approximants for powers of two

Both inventories use the entire group $G=\mathbb Z/b\mathbb Z$. The
following construction proves the needed version of the second contour
lemma. There are two separate finite approximations. First build a finite
net of dual tests. Then take bounded sums of the tests and normalize them.

## A sparse code using one entry in each block

Fix a largest order $t$ and desired mean absolute error. Choose a small
fixed mesh $\eta$ and a finite $\eta$-net $Q$ inside the closed unit disc.
Choose a fixed power of two $D$ as block size. For sufficiently large
bases this divides $b$, giving a partition into $b/D$ blocks.

A nonempty cube vertex $x+\omega\cdot h$ is uniform in the group for
fixed $x$ and uniform $h$, by translating a coordinate in $\omega$.
View the dual average of order $j$ as a multilinear expression in
$m=2^j-1$ different input masks, with the conjugations already applied.
Round the inputs to $Q$ at cost at most $m\eta$ at each $x$.

Compress each rounded mask in turn. While compressing this mask the dual
average has the form $\sum_y M(x,y)f(y)$, where
$|M(x,y)|\le D^m/b$, since all other masks are bounded by $D$.
For each block $B$, replace all but one value by zero and multiply the
surviving value by $D$. For survivor $y\in B$ the resulting error vector is
$$
  e_{B,y}(x)=\sum_{w\in B}M(x,w)f(w)-D M(x,y)f(y).
$$
It is bounded pointwise by $2D^{m+1}/b$, and its sum over all choices
of $y$ is zero. Greedily choose the survivor with nonpositive real inner
product of the error vector against the running sum of errors. Averaging
over survivors proves that such a choice exists. The mean squared error
is therefore at most $b(2D^{m+1}/b)^2$ and the mean absolute error is at
most $\eta$ for large enough $b$. Compressing all vertices and clipping
the final vector to the closed unit disc gives error at most $2m\eta$.

Each vertex in each block needs just a location and a value from $Q$.
The union of the resulting nets up through order $t$, with zero added,
has cardinality at most
$$
  (t+2)(D|Q|)^{(b/D)2^t}.
$$
After fixing $\eta$, one can make the exponential rate arbitrarily
small by choosing $D$ large, then $b$ large. No coordinatewise independence
or probabilistic limit theorem is required.

## From detecting residuals to a support function

Suppose a finite set $A$ of unit-bounded masks contains zero. Say it
detects unsuccessful approximations if, for $|z_i|,|v_i|\le K$, whenever
the residual $(z-v)/(2K)$ fails the required uniformity estimates, some
$u\in A$ satisfies
$$
  \sum_i \operatorname{Re}((z_i-v_i)u_i)\ge b\theta .
$$
For uniformity threshold $d>0$ and orders $2\le j\le t$ take
$s=\min(d,1)^{2^t}$. Failure gives correlation at least $s$ of the
normalized residual with its dual function. The preceding net with mean
absolute error $s/2$ gives the detector with $\theta=Ks$.

Let $L=K/\theta$ and choose an integer $T$ satisfying
$T\theta/2>K(L+1)$. The family $U$ contains all sums $S$ of $T$ members
of $A$, divided by $\max(1,b^{-1}\sum_i|S_i|)$. Thus $|U|\le |A|^T$,
its members have mean modulus at most one and mean square at most $T^2$.
Set $H=H(z)$ for this family. Then $0\le H\le K$.

Start with the zero vector $S$. At each step try the approximant
$$
  v_i=H\overline{S_i}/P(S_i),\qquad P(x)=\sqrt{L^2+|x|^2}.
$$
It has modulus at most $H$. If it fails, add a detecting mask $u$ to $S$.
By expanding the square and using $(P(x+u)-P(x))^2\ge0$, we have
$$
  HP(S_i+u_i)\le HP(S_i)+\operatorname{Re}(v_i u_i)+\theta/2.
$$
Adding over labels and steps, if all $T$ attempts fail then
$$
  \sum_i\operatorname{Re}(z_i S_i)\ge
  H\sum_i P(S_i)+bT\theta/2-bHL
  >H\sum_i|S_i|+Kb .
$$
In particular $\sum_i|S_i|>b$. Dividing by its mean modulus gives a
member of $U$ with normalized correlation strictly greater than $H$, a
contradiction. This proves the approximation, even with modulus bound
$H$ in place of $H+r$.

# Real character estimates used in the product argument

For $F$ bounded by one and $e(r)=\exp(2\pi i r)$, put
$S=\sum_{d=0}^{b-1}F(d)e(-xd)$ for any real $x$. The U² estimate needed
for projected masks follows from short shifts, without Fourier truncation.

Write $R(h)=\mathbb E_d F(d)\overline{F(d+h)}$ using cyclic addition.
For arbitrary unit-bounded $a,c$,
$$
  |\mathbb E_d c(d)\mathbb E_h F(d+h)a(h)|^2
  \le \mathbb E_d|\mathbb E_h F(d+h)a(h)|^2
  \le \mathbb E_{h,k}|R(k-h)|\le \|F\|_{U^2}^2.
$$
The last step is Cauchy–Schwarz and the formula for the fourth power of
the U² norm. Take $t=\min(1/2,\epsilon/4)$,
$W=\{0,\dots,\lfloor tb\rfloor\}$, $c(d)=e(-xd)$, and
$a(h)=1_W(h)e(-xh)$. For each $h\in W$, the shift of $S$ agrees with
the corresponding summand except where the cyclic addition wraps. This
happens on at most $h$ labels, costing at most $2h$ in the sum. Hence
$$
  |W||S|\le 2tb|W|+b^2\|F\|_{U^2}.
$$
Since $|W|>tb$, the choice $\|F\|_{U^2}\le t\epsilon/2$ gives
$|S|\le\epsilon b$ for all positive $b$. This estimate is uniform in $x$.

If $F$ has normalized mean-square distance at least $\zeta^2$ from
every phased real character, use the phase of $S$ in the squared distance
and expand to get $|S|\le (1-\zeta^2/2)b$. In the complementary case
write $F=\chi+2w$ with $\chi$ a phased real character. Then
$\|w\|_{U^j}^{2^j}\le\mathbb E|w|\le\zeta/2$. This makes the
near-character estimate an application of the sparse comparison and
the many-small estimate at a fixed threshold chosen before the far-case
rate.

# Lean entry points

Import `IntegralFourier` to include all the files in this argument.
The following results are in `Niceness.Audit.Circle`.

| Result | Scope |
| --- | --- |
| `bound`, `parameters` | Finite polynomial coefficient bound and choice of constants |
| `dual_cover`, `uniform_approx` | Finite dual-function nets and bounded approximants |
| `functional_eq` | Exact normalization on the sieve, including the empty case |
| `coefficient_from_products` | The finite coefficient field of `Joint.Bounds` from common and many-small product bounds |
| `discrepancy_of_character` | The eventual `Joint.Discrepancy` from sparse, far and many-small estimates |
| `real_fourier`, `far_fourier` | The two single-digit real-frequency estimates |

The arithmetic product estimates remain hypotheses in this chain. Neither
of the two contour lemmas remains a hypothesis.
