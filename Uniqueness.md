# Uniqueness of the two-pole maximizer

This continues [Inflection](Inflection.md) and uses its notation for the level radius $F$, the two outside concave portions and the Green function. Write $v=1-w$. The key estimate below extends the integrated second-variation method in Section 4 of [Zhang and Cui](https://github.com/DelicateNorman/gravity-opposite-poles/blob/15296f0f114b312759b380eaac514756a4e6aa04/proof.pdf). The partition used for that estimate depends on two stationarity moments.

For fixed $\mu>0$ call a nonzero continuous concave nonnegative radius stationary if $Q=R(K-\mu)$ is integrable, $\int QS\le0$ for every continuous concave nonnegative $S$, and $\int QR=0$. All the arguments of Section 4 of Inflection after the variational inequality apply to this definition. We will prove that there is at most one stationary radius for each multiplier.

## The belt and its signs

For $\mu\le\mu_*$ the free curve is positive and concave on the open interval by Section 3 of Inflection. At equality use continuity and the isolated double inflection. There can be no belt with the required three signs. Thus every stationary radius equals $F$. For $\mu>\mu_*$ the free curve cannot be a nonzero concave radius. Otherwise positivity, concavity and the absence of any affine interval on the analytic positive curve would give $U,V>0$ throughout and $F''\le0$, contrary to the separated outer portions. An affine segment is impossible as along a nonnegative affine line with positive interior values the two-pole field cannot be constant. If either intercept vanishes the field blows up there. Otherwise extend the analytic expression along the entire real line, where it decays at infinity.

For this latter range there is a single component $(l,r)$ of $P>0$. On it write $R=L=a+tz$, $b=a+t$. Both $a,b$ are nonnegative by concavity. In fact both are strictly positive. If $a=0$, the supporting line through zero and concavity force $R=L$ all the way back to zero, contradicting integrability of $RK$. Reflect for $b$. Moreover $\mu_*>1$ because $2xy=3$ at the critical point and
$$
 (1+x^2)^{3/2}+(1+y^2)^{3/2}<(2+x^2+y^2)^{3/2}<(x+y)^3 .
$$
Hence $l>0$ since otherwise $K(0,a)<1<\mu$ makes $P$ negative immediately to the right of zero. Similarly $r<1$. We have $K=\mu$ at both ends. Extend $L$ to the two poles and put $k(z)=K(z,L(z))$.

Every positive local maximum of $F-L$ lies in the closure of one of the outer concave portions by the supporting line argument in Inflection. There can be no positive point between two negative points inside the belt. Indeed such a maximum between them lies on the left portion or the right portion. In the first case use the left negative point and a positive point before it, which exists by $P(l)=P'(l)=0$ and $P>0$. Concavity up to the maximum gives a contradiction. The second case is symmetric. Consequently there are $l<d<e<r$ with $k-\mu$ nonnegative on the two outer intervals and nonpositive on $[d,e]$, and strictly signed apart from isolated zeros by analyticity. The first positive maximum must be on the left portion, as membership in the right would contradict concavity through the intervening dip. Likewise the last maximum is on the right. Thus $l,r$ are strictly inside their respective outer portions. Since $F-L$ rises to positive values on the left and falls from positive values on the right, strict concavity implies $k'(l)>0$, $k'(r)<0$. The two integrals $\int_l^r Q$ and $\int_l^r zQ$ vanish. In particular $P'(z)=\int_l^z Q$ has a unique zero $p$ in $(d,e)$ and is positive before $p$, negative after.

## A far-pole derivative bound

Let $n\in(d,e)$ minimize $k$ on $[d,e]$. Set $A(z)=z/(z^2+L^2)^{3/2}$, $B(z)=(1-z)/((1-z)^2+L^2)^{3/2}$. A prime denotes the full derivative along the line. Subscripts denote partial derivatives before substitution. We claim
$$
 v B_z(z)< 2 k(n)<2\mu\quad (0<z\le n).
$$
By reflection $-w A_z(z)<2\mu$ on $n\le z<1$.

At $n$ the curvature test in Large gives $n(1-n)\ge L^2$, since $k'=0$ and $k''\ge0$. We have $A'<0<B'$ there. In fact $A'\ge0\ge B'$ would imply
$$
 (2y^2-1)/(3y)\le t\le(1-2x^2)/(3x)
$$
for $x=n/L$, $y=(1-n)/L$, impossible when $xy\ge1$. The other signs are fixed by the positive weights and $k'=0$.

We have $3A'+nA''=-a(A_r)'<0$ at $n$ by differentiating Euler's identity. For the sign, the logarithmic derivative of $-A_r=3zL/(z^2+L^2)^{5/2}$ is
$$
 1/z+t/L-5(z+tL)/(z^2+L^2).
$$
With $z,L$ held fixed this is affine in $t$. At $t=L/z$ it is $-3/z$ and at $t=(L^2-2z^2)/(3zL)$ it is $-(L^2+2z^2)/(3zL^2)$. The actual slope lies between these bounds by $a>0$ and $A'<0$. Thus $3B'+nB''>0$ at $n$ by $3k'+nk''\ge0$.

Put $J(z)=2B+zB'$. We next show $J'>0$ on $(0,n]$. Use $u=L/(1-z)$, increasing from $a$, and $P_0(u)=2-u^2-3tu$. Then
$$
 z^3 B'=\frac{(u-a)^3 P_0(u)}{b^3(1+u^2)^{5/2}} .
$$
Here $P_0>0$ up to $u(n)$ since its two roots have opposite signs. The derivative of the right side with respect to $u$ has sign
$$
 C(u)=3P_0(u)(1+u^2)+(u-a)\big[P_0'(u)(1+u^2)-5uP_0(u)\big].
$$
In $s=u-a$ this is a polynomial of degree at most three with positive constant term, quadratic coefficient $-3(2a^2+ab+3)<0$ and cubic coefficient $3(b-2a)$. At the positive root of $P_0$ it is strictly negative. There are at most two positive roots counted with multiplicity, by Descartes' rule, since three changes of sign would require a positive quadratic coefficient. Thus there is just one root before the positive root of $P_0$, and it is simple. Indeed the number there is odd. Since $(z^3B')'=z^2 J'$ and $J'(n)>0$, this proves the assertion.

Finally $B_z=2B+zB'+a B_r<J$ by homogeneity about the right pole and $2A+zA'=-aA_r>0$. Therefore
$$
 v B_z(z)<v J(z)\le v J(n)< 2k(n)+n k'(n)=2k(n).
$$

## Strict stability for every affine perturbation

Along the belt write $H=k-\mu+L K_r$ and $T=-L^2 K_r>0$, so $-HL=T-Q$. Euler's identity gives
$$
 -aH=(zQ)'+L(2\mu-vB_z).
$$
This is the weighted form of the proposers' equation (7). Integrating from $l$ up to any $s\in(l,d]$ gives $\int_l^s(-H)>0$ by the far-pole bound and $Q(s)\ge0$. On $[d,p]$ we have $H<0$. Thus
$$
 \int_l^s(-H)>0\quad(l<s\le p),\qquad
 \int_s^r(-H)>0\quad(p\le s<r)
$$
where the second bound follows by reflection. Furthermore
$$
 \int_s^p(-H)L=\int_s^p T+P'(s)>0\quad(l\le s<p),\qquad
 \int_p^s(-H)L=\int_p^s T-P'(s)>0\quad(p<s\le r).
$$
These four one-sided inequalities imply
$$
 \int_l^r (-H) q^2>0
$$
for every nonzero affine $q$. First take $q=z-c$ with $c\in[l,r]$. On the part of $[l,p]$ to the left of $c$, use the first prefix inequality with the decreasing weight $(z-c)^2$. On the rest of $[l,p]$ use the suffix inequality ending at $p$ with the increasing weight $(z-c)^2/L$. Its derivative is $(z-c)(L(z)+L(c))/L(z)^2$. Apply the reflected argument on $[p,r]$. Each application is integration by parts and is strict on every nonempty interval of positive length. To cover all affine $q$ use the basis $L,z-c$ with $c=\int zT/\int T$ over the belt. They are orthogonal for this quadratic form by $-HL=T-Q$ and the two moments. The value on $L$ is $\int TL>0$ and the basis is independent since $L(c)>0$.

## Continuation and global uniqueness

For $\mu>\mu_*$ use coordinates $(l,r,a,t)$ and equations
$$
 k(l)=k(r)=\mu,\qquad \int_l^r L(k-\mu)(1,z)\,dz=(0,0).
$$
At a stationary solution the two moment derivatives with respect to the endpoints are zero. Their derivative in $(a,t)$ is the matrix of $\int H q^2$ in the basis $1,z$. Therefore the Jacobian is invertible by strict stability and the transverse endpoint derivatives. The implicit function theorem gives a unique local branch in these coordinates. It still gives stationary radii for all sufficiently close multipliers. Indeed take $F$ on the exterior and $L$ inside. The exterior remains strictly concave by compactness and the uniform end estimates in Inflection. The slope jumps have the correct strict signs by transversality. The twice-integrated $Q$ starting from zero data at $l$ has zero data at $r$ by the moments and remains positive in between. This follows close to the ends from the strict signs of $k'$ and elsewhere by compactness. Extend the potential by zero outside. It yields $\int QS\le0$ by integration against the curvature measure of $S$ and $\int QR=0$ by affinity on the belt. Also stationary radii determine their belt coordinates uniquely from the positivity set of the potential and its affine segment.

We supply the compactness details to exclude additional branches entering without a singular Jacobian. For a sequence of stationary radii with $\mu_j\to\mu>0$ their maxima are bounded by the tent bound and $\mu_j\int R_j^2=\int R_j^2 K(z,R_j)\le1$. They cannot tend to zero. Otherwise divide $\int R_jK(z,R_j)\le\mu_j\int R_j$ by $M_j=\max R_j$. Using $R_j/M_j\ge\min(z,1-z)$ on the left gives a divergent lower bound by Fatou and the pole singularity. After subselection there is local uniform convergence on the open interval to a nonzero concave radius $R$, extended by one-sided limits. Fatou applied to $\int R_jK S$ for every nonnegative concave continuous $S$ and dominated convergence for the radial moment give stationarity at $\mu$. In particular $RK$ is integrable.

For $\mu>\mu_*$ take a subsequential limit $[l_0,r_0]$ of the closed belts. Outside it $R=F$. If nondegenerate, $R$ is affine inside it by local convergence. Degeneracy is impossible since $R=F$ throughout would contradict separation of the outer portions. This limit interval must coincide with the stationary belt of $R$. Any open excess on either side would force a positive-length free segment to be affine. Thus $l_j,r_j$ converge along the subsequence to the actual endpoints, and the line parameters converge by evaluating at two interior points. This proves compactness of the stationary coordinates over compact subintervals above threshold. Each fiber is finite by isolation. Its size is locally constant by the implicit function theorem and compactness, since any extra solutions approaching a parameter would have a subsequence entering one of its finitely many branch neighborhoods.

It remains to count just above $\mu_*$. For a sequence decreasing to it the same limit argument gives $R=F_{\mu_*}$, with no affine segment. The belts therefore shrink to points. Each contains a point tending to the unique double inflection, since $F_{\mu_j}''$ is strictly positive there for all sufficiently large $j$ by the parameter derivative and $R_j$ is concave. In particular all belts lie arbitrarily close to the critical point, and their radii there converge locally uniformly to the critical free curve. Near that point and radius the derivative of $s(K(z,s)-\mu)$ in $s$ is strictly negative, since at the critical point it is $F K_r<0$. If two different stationary radii $R_1,R_2$ existed at the same sufficiently close multiplier, they would agree outside this neighborhood. Consequently
$$
 \int (Q_1-Q_2)(R_1-R_2)<0,
$$
contradicting the two stationarity inequalities tested on one another. These neighborhood assertions follow uniformly by the subsequence arguments just given. Existence of a penalized maximizer for each multiplier now gives a fiber of size one just above threshold, hence everywhere on the connected interval $(\mu_*,\infty)$.

Finally take a maximizer at prescribed volume. Its multiplier and the variational inequalities from Inflection make it stationary, so it coincides with the unique penalized maximizer at that multiplier. Every other maximizer at this volume must then attain the same penalized value at that very multiplier and hence be identical. Strict section rearrangement gives uniqueness as a convex body. Together with the single-component proof, this proves the claimed description for every weight and volume at the level of the written argument.

## Verification status

The continuation section above is an alternative written argument. The main proof uses [Tilt](Tilt.md) after the strict stability estimate. The symbolic ingredients of the curvature analysis and the previously documented large-volume radius theorem have Lean certificates. The new theorem [stableIntegral](submission/BeltIntegral.lean) proves strict positivity of the leading minor and determinant for the matrix of the negative second variation from the two integral moment equalities and [BeltData](submission/FullGain.lean). The two [HalfBelt](submission/HalfGain.lean) structures encode the sign intervals, an interior minimum below the target level in each orientation, and the signed primitive of the residual vanishing at the split. For the right half use $1-z$ and $-P'(1-z)$. Both halves can use the same physical minimum. [FarBound](submission/FarBound.lean) proves the far-pole derivative bound directly from a local minimum. The Lean proof of the cubic sign in [FarCubic](submission/FarCubic.lean) uses divided differences. In [FrontGain](submission/FrontGain.lean) and [Variation](submission/Variation.lean), integration by parts is implemented by differentiating the corrected antiderivatives on each subinterval. The fundamental theorem of calculus converts back to integrals at the end. The [scalar proof](submission/StationLocation.lean) uses this estimate via [RootGeometry](submission/RootGeometry.lean) to deduce unconditional uniqueness. See [the final theorem](submission/PC91424.lean).
