# Two-pole gravity above a weight-independent volume threshold

Large-volume theorem for [PC-91424](https://openrsi.foundation/openrsi-physics/#commons/p/PC-91424) · [official statement](official.json) · [proposer's manuscript](https://github.com/DelicateNorman/gravity-opposite-poles/blob/15296f0f114b312759b380eaac514756a4e6aa04/proof.pdf)

**Theorem.** Fix any weight $0<w<1$. If $V/\pi\ge 17/54$, there is a unique maximizer. Its circular sections are centered on the axis, its radius is strictly concave and the level equation in the question holds throughout $0<z<1$. Thus the affine interval can be empty. The small-volume argument is in [Inflection](Inflection.md) and [Uniqueness](Uniqueness.md). The constant is sufficient and no sharpness is claimed.

The proposers solve the equal-weight case at all volumes. For general weights their §6 proves an empty belt under $V/\pi\ge (5/3)\min(w,1-w)^{-2/3}$. The new ingredients here are the curvature certificate for $R^2>z(1-z)$, an affine comparison at a point of contact, and a polynomial majorant for area. We use the setup in their §§1 and 6. The algebraic certificate and the entire one-dimensional optimization statement are proved in [Lean](submission/Optimum.lean).

## Reduction from bodies

For a convex body with the prescribed poles, let $\pi S(z)^2$ denote the area of its section. The planar Brunn–Minkowski inequality and convexity give concavity of $S$. It is continuous also at the endpoints. Indeed compactness puts nearby sections inside any prescribed open neighborhood of the endpoint section for sufficiently small separations, giving upper semicontinuity of area by outer regularity. Linear interpolation with an interior section gives lower semicontinuity. All interior sections have positive area by interpolation from a single positive-area section to the two poles.

For $0<z<1$ the integrand for the weighted pull is strictly decreasing in radial distance. Replacing a section by the centered disk of the same area increases the integral strictly unless they agree up to a null set, by comparing the exchanged parts at the boundary radius. Integration over sections and polar coordinates give the weighted objective divided by $2\pi G\rho$ as at most
$$
  1-\int_0^1 \left(\frac{wz}{\sqrt{z^2+S^2}}+
               \frac{(1-w)(1-z)}{\sqrt{(1-z)^2+S^2}}\right)dz.
$$
Every nonnegative continuous concave radius gives an admissible body at its own volume. Equality in the rearrangement gives equality of bodies up to measure zero by Fubini, hence equality because full-dimensional compact convex sets are closures of their interiors. [Physical](Physical.md) gives the full formal reduction. The auxiliary large-volume theorem starts with the last integral and allows arbitrary continuous nonnegative competitors on $[0,1]$, even without concavity.

## Choosing the multiplier

Write $K(z,r)=wz/(z^2+r^2)^{3/2}+(1-w)(1-z)/((1-z)^2+r^2)^{3/2}$. For $\mu>0$ let $R_\mu$ solve $K=\mu$ at a positive radius, or take zero if there is no positive solution. In [Inverse](submission/Inverse.lean) and [Family](submission/Family.lean), strict radial decrease at positive radius and decay at infinity give this radius. For any $s>0$, $R_\mu>s$ iff $K(z,s)>\mu$, and $R_\mu<s$ iff $K(z,s)<\mu$. These tests give joint continuity even at a pole where the solution vanishes.

At $r^2=z(1-z)$ the level is $w/\sqrt z+(1-w)/\sqrt{1-z}>1$ in the interior. Hence for $0<\mu\le1$ the radius satisfies $R_\mu^2>z(1-z)$. Conversely put $H(z)=z(1-z)+4/27$. For $x=z,1-z$ we have
$$
 (x^2+H)^3-x^2=(x-8/27)^2(x+1/27)\ge0.
$$
Thus $K(z,\sqrt H)\le 1$ and $\int R_1^2\le\int H=17/54$. Every fixed positive test radius has a strictly positive minimum field on the compact height interval. The integral of $R_\mu^2$ therefore becomes arbitrarily large as $\mu$ decreases to zero. Continuity gives the desired multiplier by the intermediate value theorem. See [Cap](submission/Cap.lean), [Ends](submission/Ends.lean), [Volume](submission/Volume.lean) and [Exist](submission/Exist.lean).

## The curvature certificate

At a contact point put $u=z/r$, $v=(1-z)/r$, $a=wz/(z^2+r^2)^{5/2}$, $b=(1-w)(1-z)/((1-z)^2+r^2)^{5/2}$, and $\lambda=b/(a+b)$. Suppose $K$ is stationary along an affine radius of slope $t$. Differentiation in [Pull](submission/Pull.lean) and [Line](submission/Line.lean) gives
$$
 t=(1-\lambda)\frac{1-2u^2}{3u}-\lambda\frac{1-2v^2}{3v}.
$$
Use this relation to simplify the second derivative along the line. After division by $a+b$ it equals
$$
 (1-\lambda)B(u,t)+\lambda B(v,-t),\qquad
 B(u,t)=\frac{6u^2-9+6u(3-2u^2)t-(6+21u^2)t^2}{1+u^2}.
$$
See [Jets](submission/Jets.lean). We claim strict negativity whenever $uv<1$. Interchange the poles if needed to arrange $u\le v$. For $2v^2\le3$, completion of the square makes both terms nonpositive with the first strictly negative. Otherwise put $p=uv$, $x=1/v^2$. Now $0<p<1$ and $0<x<2/3$. Multiply the weighted sum by $-9u^2(1+u^2)(1+x)$ and substitute $3ut=(1-\lambda)(1-2p^2x)+\lambda p(2-x)$. The resulting polynomial is $J$ of [Certificate](submission/Certificate.lean). Lean checks by ring normalization that $16J$ is a sum of 124 positive monomials in $p,1-p,x,2-3x,\lambda,1-\lambda$. The identity and its sign can be verified without running the coefficient generator. See [Shape](submission/Shape.lean) for the change of variables.

If a chord is on or above $R_\mu$ at some interior point, minimize the difference between the radius and the chord on the closed chord interval. The minimum occurs at an interior point, possibly tied with the endpoints. Translating the chord down by the deficit gives a positive local lower support there. The field along that line has a local minimum by radial decrease. Its second derivative is therefore nonnegative, contradicting the preceding certificate. See [AtMinimum](submission/AtMinimum.lean), [Barrier](submission/Barrier.lean), and [Profile](submission/Profile.lean).

## Strict global optimality

For $x>0$ put $d_s=\sqrt{x^2+s^2}$. For radii $r,t\ge0$ the exact identity
$$
 2x/d_t-2x/d_r+(x/d_r^3)(t^2-r^2)
 =\frac{x(d_t-d_r)^2(d_t+2d_r)}{d_r^3d_t}
$$
is strictly positive for distinct radii. Apply it to both poles with $r=R_\mu(z)$ and the competing $t=S(z)$. The weighted coefficient of $t^2-r^2$ is $\mu$. Its integral cancels at fixed volume. Equality gives identical radii almost everywhere and therefore everywhere. See [Cost](submission/Cost.lean), [Objective](submission/Objective.lean), and [Optimum](submission/Optimum.lean).

## Scope

The Lean theorem uses $V$ for the volume divided by $\pi$. The [full build](check.sh) includes this theorem and the argument for smaller volumes.
