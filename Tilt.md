# A scalar alternative to continuation

This is a written replacement for the continuation argument of [Uniqueness](Uniqueness.md). It uses the same Hessian estimate. The parameter here varies the ratio of the two extrapolated intercepts at **fixed** $\mu$. Only a scalar crossing argument is needed. The entire uniqueness proof for the continuous concave radius problem is formalized in Lean. The last section gives the links.

## The two caps

Work at $0<w<1$ with the free radius $F$. At or below the critical level stationary uniqueness follows from [lowStationary](submission/AllProfiles.lean). Fix a larger level, so in particular $\mu>1$, and $F(0)=F(1)=0$. Call a point good if $F>0$, the tangent has both intercepts positive and $F''<0$. By [unbroken](submission/Unbroken.lean) and the uniform pole bounds the complement in the open unit interval is empty or a compact interval. If there are fewer than two bad points, $F$ is concave. Indeed in the singleton case the point satisfies the weak inequalities by [mildClosed](submission/CapCont.lean), including strict positivity of the radius. Use [mildConcave](submission/CapConcave.lean). The free profile then gives uniqueness by [belowThreshold](submission/LowLevel.lean), whose proof needs only admissibility of the free radius.

Write $[c,d]$ for the remaining case, $0<c<d<1$. The two closed caps $[0,c]$ and $[d,1]$ have strictly concave $F$, positive away from the poles. Endpoint positivity at $c,d$ follows by the same limit argument. Strict concavity follows from the negative second derivative on each open cap. No affine function $L$ with positive intercepts can have $F-L$ attaining a positive local maximum in $(c,d)$. At such a point, $L$ translated up by the maximum would be an upper support with two positive intercepts. Apply [supportData](submission/CapConcave.lean) and [atUpper](submission/CapsSolved.lean) to obtain a contradiction to having a bad point on each side.

If $F$ itself is concave the proof is already complete. Hence assume otherwise throughout the construction below.

## One balance equation for every tilt

For $s>-1$ put $h_s(z)=1+sz$, $L=\lambda h_s$ with $\lambda>0$. Define $u(s),v(s)$ as the maximizers of $F/h_s$ on the left and right caps, respectively. Each maximum is positive, unique and continuous in $s$. For uniqueness subtract the maximizing multiple of $h_s$ from $F$ and use strict concavity. For continuity use subsequences on the fixed compact caps. We have $0<u\le c<d\le v<1$.

Put $D(z)=K(z,L(z))-\mu$. Define
$$
 W(z)=\begin{cases}
 D(z),& u\le z\le v,\\
 \max(D(z),0),&\text{elsewhere}.
 \end{cases}
 \qquad
 M(\lambda,s)=\int_0^1 h_s^2 W,\qquad
 N(\lambda,s)=\int_0^1 z h_s W.
$$
The cutoff depends only on $s$. Its role is to allow a continuous definition even at tilts with only one positive lobe. Both integrals are continuous by bounded convergence locally in $(\lambda,s)$, since only the two moving cutoff points can obstruct pointwise convergence. For each fixed tilt, $M$ is strictly decreasing by strict decrease of $K$ on the fixed interior interval $[c,d]$ and weak decrease elsewhere. It is negative for large $\lambda$, since $h_s$ has a positive minimum. As $\lambda$ tends to zero it tends to positive infinity, since $W\ge D$ and $\int h_s^2K(z,0)\,dz$ diverges already at the left pole. Monotone convergence applies to the nonnegative kernel term. Hence there is exactly one $\lambda(s)>0$ with $M=0$. Continuity follows by testing at any two scales straddling the root.

## Every common zero has two lobes

At a common zero we have $\int LW=\int zLW=0$ by $h_s=1+sz$. The residual cannot vanish almost everywhere. Otherwise $F=L$ throughout $[u,v]$ by continuity, and in particular $F$ would be affine on an open interval with $K=\mu$. For a line with two positive intercepts the field along the line is real analytic on the entire real axis and tends to zero at infinity. Alternatively, a constant field on an interval implies $G_2=G_3=0$ there and contradicts [uniqueEvent](submission/UniqueEvent.lean).

On the left cap, $F/h_s$ increases strictly up to $u$ and decreases strictly thereafter. This follows by strict concavity after subtracting an arbitrary multiple of $h_s$. The analogous assertion holds on the right. In the middle, no positive value of $F-L$ can lie between two nonpositive ones by the local maximum exclusion. Hence the positive set has at most two components, each touching a cap, with each such cap containing its own positive maximum of $F/h_s-\lambda$. A component traversing both caps leaves no negative part of $W$. If only the left cap is positive, $W$ is nonnegative followed by nonpositive. Indeed the negative part before the first positive point is clipped away and a further positive component would require positivity on the right cap. With only the right cap positive the signs reverse. Neither order is compatible with the two vanishing moments of $LW$ unless it vanishes almost everywhere, as seen by integrating against $z$ minus a sign change point. These arguments also cover a zero maximum on one cap.

Thus $D(u),D(v)>0$. There is a first zero $l\in(0,u)$ and a last zero $r\in(v,1)$, both transverse by strict concavity and positive values farther inside their caps. We have $W=D$ on $[l,r]$ and zero elsewhere. On this interval the signs of $D$ occur in the order positive, negative, positive with all three signs realized on open subintervals. Indeed the cap superlevel sets are intervals and a positive island between negative values in the core would contradict the local maximum test. Any such island touching a cap would have to lie in the same positive component as that cap's maximum. Isolated zeros cause no difficulty.

Take $Q=LD$. Its integral from $l$ vanishes at $r$. This primitive is positive at the end of the first lobe and negative at the start of the last. Choose a zero $p$ between them. Then the primitive is nonnegative up to $p$ and nonpositive after it. A negative minimum of $D$ on the middle part supplies the interior minimum in both orientations. These are precisely the sign and moment data for [stableIntegral](submission/BeltIntegral.lean). In particular for $H=K-\mu+LK_r$ the matrix
$$
 \mathcal H=\int_l^r H\begin{pmatrix}1&z\\z&z^2\end{pmatrix}dz
$$
has positive determinant.

## Crossing direction by finite differences

The following argument avoids differentiating either contact root or either cutoff. Write $I=\int LW$ and $J=\int zLW$, so $I+sJ=\lambda M$ and $J=\lambda N$. Work on the continuous curve $\lambda(s)$ and fix a common zero at $s$, of scale $\lambda$. For a nearby tilt $t$ of scale $\eta=\lambda(t)$, write $L_0=\lambda h_s,L_1=\eta h_t$. The moving cutoffs can be replaced by the fixed $u(s),v(s)$ because both untruncated residuals are strictly positive near these two points. This is [freeze](submission/TiltFreeze.lean).

For $Q_i=L_i(K(z,L_i)-\mu)$, take the negative secant $D_{01}$ such that
$$
 Q_0-Q_1=D_{01}(L_1-L_0).
$$
The continuous extension is given by factoring the kernel difference in [TiltKernel](submission/TiltKernel.lean). Its limit is $-H$. Outside the fixed cutoffs multiply $D_{01}$ by the secant of $q\mapsto\max(q,0)$ between $Q_0,Q_1$. On the diagonal take this last factor to be one for positive arguments, zero otherwise. The resulting function $D^*_{01}$ gives the same identity for the clipped residuals. It is bounded in absolute value by $|D_{01}|$, locally uniformly bounded since the two line heights are strictly positive on a compact interval. Except at the two outer roots, it tends to $-H$ on $(l,r)$ and to zero outside. Dominated convergence therefore gives
$$
 \begin{pmatrix}A&B\\B&C\end{pmatrix}
 =\int_0^1 D^*_{01}\begin{pmatrix}1&z\\z&z^2\end{pmatrix}dz
 \ \longrightarrow\
 -\int_l^r H\begin{pmatrix}1&z\\z&z^2\end{pmatrix}dz .
$$
The limiting matrix is positive definite by [stableIntegral](submission/BeltIntegral.lean). Consequently both $AC-B^2$ and $A+(s+t)B+stC$ are positive for all sufficiently close $t$. The moment vector at $t$ is precisely the negative of the displayed secant matrix times $(\eta-\lambda,\eta t-\lambda s)^\top$. Using $I+tJ=0$ at $t$ gives the exact identity
$$
 [A+(s+t)B+stC]\,J(t)=\eta(AC-B^2)(s-t).
$$
Thus $J$ is strictly positive just to the left of each zero and strictly negative just to the right. A continuous real function on an interval with this property has at most one zero. Between two such zeros take the first zero after a negative point and before a positive point. It cannot cross downward. This is [onlyZero](submission/TiltSign.lean).

## Returning to the variational problem

If $F$ is not concave, any stationary radius has a nonempty belt by complementarity and [oneBelt](submission/OneBelt.lean). Its line has two positive intercepts and its contact points lie in the open unit interval, as proved in the first part of [Uniqueness](Uniqueness.md). The clamped potential and the moment conditions give positive values of $F-L$ arbitrarily close to each end from inside, separated by a negative value. Outside the belt $F=R\le L$ by concavity of $R$. The preceding cap argument forces one positive lobe on each cap. Thus the contact points are exactly the first and last roots above and the stationary line produces a common zero of $M,N$. There is at most one such line. Its extreme roots and the free exterior determine the entire radius. This proves uniqueness at fixed multiplier, which transfers to fixed volume by [uniqueTransfer](submission/AllVolumes.lean).

## Formal coverage

[TwoCaps](submission/TwoCaps.lean) selects the two strict caps when the free profile is not concave. [TiltSummit](submission/TiltSummit.lean) proves uniqueness and continuity of the maximizers on both. [TiltDensity](submission/TiltDensity.lean), [TiltOrder](submission/TiltOrder.lean) and [TiltRadial](submission/TiltRadial.lean) prove continuity, strict radial decrease and opposite signs at small and large scales. The small-scale proof uses Fatou and the previously formalized divergence at the pole. [TiltScale](submission/TiltScale.lean) selects the continuous scale. [TiltClip](submission/TiltClip.lean), [TiltMoment](submission/TiltMoment.lean), [TiltWings](submission/TiltWings.lean), [TiltFreeze](submission/TiltFreeze.lean) and [TiltStable](submission/TiltStable.lean) give the exact secant construction and the positivity at a common zero with the prescribed sign geometry. [TiltUnique](submission/TiltUnique.lean) gives the resulting uniqueness criterion.

### Closing the two geometric implications

[NoZeroLine](submission/NoZeroLine.lean) excludes an affine interval of the free radius by uniqueness of the exceptional point. [TiltPeak](submission/TiltPeak.lean) shows that a positive local maximum of $F/h_s$ must be one of the two selected maxima. [TiltMiddle](submission/TiltMiddle.lean) therefore makes the nonpositive set of the residual between them an interval. [TiltForbidden](submission/TiltForbidden.lean) excludes any nonzero affine test whose product with the clipped residual has constant weak sign at a common zero. It uses both moments and the no-affine-interval result. [TiltBlock](submission/TiltBlock.lean) applies that test to locate the negative portion strictly between the two maxima. [TiltChord](submission/TiltChord.lean) and [TiltEdges](submission/TiltEdges.lean) give the outer roots. [TiltPulse](submission/TiltPulse.lean) proves the sign pattern and locates a splitting point using an antiderivative. [TiltMinimum](submission/TiltMinimum.lean) reflects the data for the second pole. [RootGeometry](submission/RootGeometry.lean) now supplies both halves of the stability estimate and proves that the pair of moment equations has at most one solution.

[StationGap](submission/StationGap.lean) extracts the positive component of the potential when the free radius is not concave. [StationLine](submission/StationLine.lean) proves strict positivity of the extrapolated intercepts. [StationSummit](submission/StationSummit.lean) finds positive values at both selected maxima from the positive-negative-positive test. [StationWings](submission/StationWings.lean) matches the positive component endpoints with the extreme roots. [StationLocation](submission/StationLocation.lean) integrates the derivatives of $P'$ and $zP'-P$ to obtain the two zero moments. It then proves stationary uniqueness at each multiplier. Thus both geometric implications in [TiltReduction](submission/TiltReduction.lean) have proofs. The unconditional one-dimensional result with all kernels displayed is [radiusExplicit](submission/RadiusSolution.lean).
