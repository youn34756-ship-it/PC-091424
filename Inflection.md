# An admissible inflection test for the two-pole gravity problem

Local working paper on PC-91424. Let $K(z,r)=wz/(z^2+r^2)^{3/2}+(1-w)(1-z)/((1-z)^2+r^2)^{3/2}$ where $0<w<1$. Write $F(z)$ for the unique positive solution of $K(z,F)=\mu$ wherever it exists, extended by zero if $K(z,0)\le\mu$. Derivatives below are taken only where $F>0$. Define $U=F-zF'$, $V=F+(1-z)F'$. The tangent line at $z$ has strictly positive extrapolated pole radii iff $U,V>0$. Call such a tangent admissible.

## 1. Double inflections

**Claim.** If $U,V>0$ and $F''=F'''=0$, then for $x=z/F,\ y=(1-z)/F,\ t=F'$,
$$
 xy=3/2,\qquad t=2(y-x)/5,\qquad
 \frac{w}{1-w}=\left(\frac{1+x^2}{1+y^2}\right)^{3/2}.
$$
Conversely these data yield a double inflection. There is exactly one such event for fixed weight as $\mu$ ranges over the positive axis. Its level is
$$
 \mu_*=\frac{(x+y)^3}{(1+x^2)^{3/2}+(1+y^2)^{3/2}}.
$$
Indeed, with $y=3/(2x)$ the weight ratio increases strictly from zero to infinity. The displayed tangent satisfies $1-xt>0$ and $1+yt>0$.

### Elimination

Normalize radius to one by dilation at the point. For a single pole define $A_j(x,t)$ by differentiating $(x+s)((x+s)^2+(1+ts)^2)^{-3/2}$ at $s=0$ exactly $j$ times and multiplying by $(1+x^2)^{3/2+j}$. Let $B_j=(-1)^j A_j(y,-t)$. The two columns of normalized derivatives of order $j=1,2,3$ have a positive linear dependence, by implicit differentiation with $F''=F'''=0$. Consequently, for $j=2,3$ the polynomials
$$
 \frac{A_1 B_j(1+x^2)^{j-1}-A_j B_1(1+y^2)^{j-1}}{3(x+y)}
$$
both vanish. Denote these expressions by $M,N$ respectively. They are polynomials in $p=xy$, $d=x-y$, $t$. By reversing the poles we may assume $x\ge y$. Necessarily $p\ge1$ by the curvature test in [Large.md](Large.md) and [Jets.lean](submission/Jets.lean).

The exact verification is [inflection.py](inflection.py) using [jets.py](jets.py). Run it with Python and SymPy 1.14.0. All identities are over the rationals, with no floating-point root tests. The [output](inflection.log) records degrees, term counts and smallest nonzero coefficients. Eliminating $t$ gives
$$
 \operatorname{Res}_t(M,N)=-60dp(2p-3)(2p-1)(d^2+(p+1)^2)^7 H(d,p).
$$
The exceptional case $d=0$ uses the resultant after specialization, namely
$-16(p+1)^{11}(2p-3)(2p-1)(54p^2+13p-6)^2$. It forces $p=3/2$ and then $M=125t^2/2$. For $p=3/2$, $d>0$, the last linear subresultant is a strictly positive multiple of $2d+5t$, forcing the stated slope. At those parameters $A_1=-4(1+x^2)/5$, $B_1=4(1+y^2)/5$, giving the weight and level formulas.

### Excluding H

Here and below the substitution variables $h,z_0,q$ are nonnegative. To test a strict polynomial sign after a rational substitution, clear the positive denominators and check that all coefficients of the indicated sign are nonnegative with a positive constant term. There are five tests.

1. For $1\le p<13$, $-H(d,(1+13h)/(1+h))>0$ by the coefficient test.
2. For $p\ge13$ let $b=y^2$, so $0<b\le p$, $d=(p-b)/y$ and $k=yt\in(-1,b/p)$. Set $\widetilde H=y^8H$, $\widetilde M=y^4M$ and $\widetilde N=y^7N$, substituting $d=(p-b)/y$, $t=k/y$ and $y^2=b$. These are polynomials in $b,p,k$. If $b<4/3$, test $-\widetilde H$ with $b=4z_0/(3+3z_0)$, $p=13+h$.
3. For $b\ge2$, set $b=2+z_0$, $p=(15+z_0)/2+h$, $k=(bq/p-1)/(1+q)$. This covers the required range because $2p\ge13+b$. The test gives $-\widetilde M>0$.
4. In the remaining strip use $b=(4/3+2z_0)/(1+z_0)$ and $p=13+h$. If $-1<k<-1/8$, use $k=(-1-q/8)/(1+q)$ to get $-\widetilde M>0$.
5. In the same strip if $-1/8\le k<b/p$, set $k=(bq/p-1/8)/(1+q)$. In $p^4(1+q)^4\widetilde N$, all five coefficients of $q$ are strictly positive by the test in $z_0,h$.

Thus the additional resultant factor never yields a simultaneous zero with an admissible tangent.

### Direction of the event

At the critical point take the common scale $w/(1+x^2)^{3/2}=(1-w)/(1+y^2)^{3/2}$ out of the normalized derivatives. The first three derivatives along the tangent vanish. The fourth is
$$
 -24(x^2+3)(2x^2+3)(4x^2+3)/(125x^3)<0 .
$$
As $K_r<0$ this implies $F''''<0$. Writing $D=\partial_z+t\partial_r$ with $t$ held fixed, implicit differentiation gives
$$
 \partial_\mu F''=-\frac{D^2K_r-2(DK_r)^2/K_r}{K_r^2}
$$
at this event. With the same unit radius and common positive factor removed, the numerator inside the negative sign is
$$
 -6(2x^2+3)(4x^4+18x^2+9)/(5x(1+x^2)(4x^2+9)).
$$
Thus increasing the multiplier creates one region of positive curvature locally.

## 2. Boundary crossings

Consider a zero of $F''$ where $V=0$, hence $t=-1/y$. By the first two normalized derivative equations, the determinant of the two columns at orders one and two is zero. At this tangent slope it equals
$$
 \frac{-6(x+y)(2x^3 y-4x^2-3xy+1)}{y^2(1+x^2)^2}.
$$
As $p\ge1$, we obtain $p>2$, $y^2=2p^2(p-2)/(3p-1)$, and $x=p/y$. The ratio of the two scale factors $w/(1+x^2)^{3/2}$ and $(1-w)/(1+y^2)^{3/2}$ is $10p/(4p-3)$ by the first derivative. Thus
$$
 \left(\frac w{1-w}\right)^2=
 \frac{3125p^2(3p-1)^3}{2(p-2)^3(4p-3)^2(2p^2-2p+1)^3}.
$$
The right hand side decreases strictly from infinity to zero on $(2,\infty)$. With radius one and the right scale factor removed,
$$
 D^3 K=\frac{6(2p+1)^2(6p^2-9p+4)}{5p^2(p-2)(4p-3)}>0,\qquad
 y(K_r-y D K_r)=
 \frac{-12p^2(p-2)(2p+1)(4p^2-6p+1)}{(3p-1)(4p-3)(2p^2-2p+1)}<0 .
$$
The identities and the weight derivative are verified by [border.py](border.py), which also checks the interior parameter derivative. Thus $F'''>0$ and $V_\mu=(K_r-(1-z)D K_r)/K_r^2<0$. As $V_z=(1-z)F''=0$ at this point, the unique nearby inflection passes from $V>0$ to $V<0$ as $\mu$ increases. Reflection gives the corresponding loss at $U=0$, with $F'''<0$.

## 3. The two outer concave portions

For fixed $w,\mu$, let
$$
 C_\mu=\{0<z<1:F>0,\ U>0,\ V>0,\ F''<0\}.
$$
This set consists only of intervals attached to the ends, with the possibility of one interval covering everything. More precisely, each component of $C_\mu$ has 0 or 1 in its closure. We give the continuation details since a drawing of the level curves could miss a short intermediate interval.

On any compact multiplier range away from zero, sufficiently close to either pole the free curve exists and has $F^2>z(1-z)$ uniformly. Indeed evaluating $K$ at $r^2=z(1-z)$ gives $w/\sqrt z+(1-w)/\sqrt{1-z}$. Hence $F''<0$ near each end. Both intercepts there are positive. For example near zero $U>0$ by strict concavity and boundedness down to zero. To see $V>0$, its sign is that of $(1-z)K_z-F K_r$. With $y_0=1-z$, the right pole contributes $2(1-w)y_0/(y_0^2+F^2)^{3/2}>0$, and the left pole contributes
$$
 w\big[y_0(F^2-2z^2)+3zF^2\big]/(z^2+F^2)^{5/2}>0
$$
for small $z$. The opposite end follows by reflection. Furthermore points of $\overline{C_\mu}$ cannot approach a free zero in the interior, even as the multiplier varies on this compact range. On such a sequence the intercept conditions give $-F/(1-z)\le t\le F/z$, hence $t\to0$. Then $D^2 K\to K_{zz}(z,0)>0$ at the limit, contradicting $F''=-D^2 K/K_r\le0$.

For sufficiently small $\mu$ all points belong to $C_\mu$, by the same evaluation at $F^2=z(1-z)$ and strict concavity. Track the boundary of $C_\mu$ as $\mu$ increases. Away from the poles and the zero set the defining functions are analytic. A boundary with just one equality is locally a simple moving endpoint unless $F''=F'''=0$, since $U_z=-zF''$ and $V_z=(1-z)F''$. The two intercepts cannot vanish together. The simple endpoints are finite at each regular parameter by compactness and local isolation. The preceding uniform exclusions prevent loss through the ends of the domain. On compact subintervals without exceptional parameters, the implicit function theorem therefore keeps the ordering and types of endpoints constant.

At the unique double inflection of Section 1 the function $F''$ has a strict nondegenerate local maximum at zero and increases with the parameter. Just before the event the whole neighborhood belongs to $C_\mu$. At and after it, the interval splits into two. At a $V=0$ crossing, $F''$ increases through zero as $z$ increases and $V$ has a nondegenerate local minimum there, decreasing through zero as $\mu$ increases. Locally $C_\mu$ is to the left of the inflection. Its right endpoint merely changes from the inflection to the left zero of $V$. At $U=0$ the reflected statement holds. These boundary events do not split or create intervals. Events at distinct sites with equal multipliers can be handled in disjoint neighborhoods. In particular only the double inflection can open an interior gap. This proves the assertion.

A useful consequence is that every point with $F>0,\ U,V>0,\ F''\le0$ lies in the closure of one of these outer portions. When the second derivative vanishes this follows from simplicity or the strict maximum at the double inflection.

## 4. Variational consequence for all volumes

The reduction to continuous concave nonnegative radii and strict section rearrangement is recalled in [Large.md](Large.md). Existence follows by compactness. A concave radius attaining maximum $M$ dominates the tent joining its maximum to zero at the two ends, so $M^2\le 3V/\pi$. Uniform bounds give subsequential compactness on closed interior subintervals, by the slope bounds. Extend the limiting concave radius by its one-sided limits. Dominated convergence gives the volume and the objective. The same compactness argument gives a maximum for each penalized objective with multiplier $\mu>0$, since the pull is bounded and the zero radius can be improved by a small constant radius.

Write $R$ for a fixed-volume maximizer, positive on the open interval. Put
$$
 \mu=\frac{\int R^2 K(z,R)\,dz}{\int R^2\,dz},\qquad Q(z)=R(z)(K(z,R(z))-\mu).
$$
The numerator is finite and positive since each term $R^2 z/(z^2+R^2)^{3/2}$ is bounded. For every continuous concave nonnegative $S$,
$$
 \int Q S\le0,\qquad \int Q R=0 .
$$
Indeed add $\epsilon S$ and rescale to preserve the squared norm. The rescaling factor has derivative $-\int RS/\int R^2$ at zero. Its contribution converges by the uniform bound on the logarithmic radial derivative of the reward just used. The unscaled increment in reward is nonnegative, so Fatou gives the inequality, even before knowing integrability of $RK$. Taking $S=1$ gives that integrability. For an optimizer at fixed penalty the argument uses addition directly and radial scaling in both directions.

Define $G(z,t)=\min(z,t)(1-\max(z,t))$ and $P(t)=-\int G(z,t)Q(z)\,dz$. Testing against tents shows $P\ge0$, with $P(0)=P(1)=0$, $P''=Q$ on the open interval and $P\in C^1[0,1]$. Since a concave radius is its endpoint chord plus the Green potential of its nonnegative curvature measure $-R''$, the complementary equality implies that $R$ is affine wherever $P>0$. Indeed, integrate the representation against $Q$. The chord terms are nonpositive and the measure term is $-\int P\,d(-R'')$. Interchanging the integrals is justified using $|Q|$ and the bounded potential. The representation itself follows first on compact subintervals by integration of the distributional second derivative, then by increasing those intervals to the open unit interval.

The [support-slope proof](Variation.md) gives the same affinity conclusion directly from the inequality and is formalized.

At each pole $P'=0$ as well. If the radius there is positive, the corresponding endpoint chord term must vanish, which gives this assertion. If it is zero and the derivative is nonzero, $P>0$ on a one-sided neighborhood. An affine radius through that pole would make $RK$ diverge as a positive constant times inverse distance, contradicting integrability.

On a component $(l,r)$ of $P>0$, the four zero boundary data for $P,P'$ force $Q$ to have three ordered values of signs $+,-,+$. For instance, the mean value theorem gives positive and then negative values of $P'$ between the endpoints, and applying it again proves the signs. These are exactly the signs of $F-R$. Such a component cannot lie in one outer concave portion of Section 3, since $F-R$ would be concave on it.

Suppose there were two distinct components, with one to the left of the other. Choose a negative point of $F-R$ in each, with positive points on both sides in the respective component. Between these two negative points $F-R$ attains a strictly positive maximum at some $c$. Then $F(c)>0$ and a supporting line of $R$ at $c$, translated upward by that maximum, touches $F$ from above locally. Its two extrapolated endpoints are strictly positive by concavity of $R$. Thus $F'(c)$ is the slope of that line, $U(c),V(c)>0$ and $F''(c)\le0$. Section 3 puts $c$ in the closure of an outer concave portion. If attached to zero, $F$ is concave from the left end up to $c$. The left negative point has positive neighbors on both sides in the same affine component before $c$ (use $c$ itself on the right if necessary). This is impossible. The right portion gives the symmetric contradiction. There is at most one component.

On the complement outside its closure $Q=P''=0$, so $K(z,R)=\mu$. **This establishes the one-belt structure of every maximizer, subject to the exact elimination checks above.** No uniqueness follows from the component count alone.


## 5. Exact proof artifacts and limits

The algebraic double-inflection classification is [DoubleInflection.lean](submission/DoubleInflection.lean). The inputs in [Flat.lean](submission/Flat.lean) are the three normalized derivative equations, positive variables and strict admissibility of the tangent line. The proof first obtains $xy\ge1$ from the large-volume curvature lemma. It uses a [Bézout identity](submission/Eliminate.lean) directly for the two polynomials $M,N$, valid even at $x=y$, and [JetElim](submission/JetElim.lean) to exclude the extra factor. [Event](submission/Event.lean) obtains the exact slope, the equal normalized factors and the fourth derivative sign. [BorderSigns](submission/BorderSigns.lean) proves the signs of the normalized derivatives controlling the boundary crossing and the interior parameter variation. To build and replay these claims, use Bash with Lean 4.35.0 and Mathlib on LEAN_PATH and run the [full build](check.sh).

These are algebraic statements about the jets. The connection with the derivatives of the implicit level curve, continuation of the outer portions, and the variational argument in Sections 3–4 are written arguments. The subsequent [uniqueness argument](Uniqueness.md) treats the general case.
