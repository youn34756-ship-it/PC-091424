# From three-dimensional gravity to a concave radius

We use height first, followed by the horizontal pair. The distance in the integrand is explicitly Euclidean. Volume is product Lebesgue measure. Multiplication by the positive factor $G\rho$ preserves all strict comparisons. See [the final theorem](submission/PC91424.lean).

## Area of a mixture of sections

Let $A,B,C$ be nonempty compact convex subsets of the plane with $aA+bB\subseteq C$, where $a,b\ge0$ and $a+b=1$. Here $|A|$ denotes area. We need
$$
\sqrt{|C|}\ \ge\ a\sqrt{|A|}+b\sqrt{|B|}.
$$
For each $A$ form
$$
D_A=\{(x,t)\mid t\ge0,\ \exists y,\ (x,y),(x,y+t)\in A\}.
$$
This is a compact convex set by projection of the compact convex set of ordered pairs on the same vertical line. Each nonempty vertical section is a closed interval starting at zero, of the same length as the original section. Fubini gives $|D_A|=|A|$. Mixing pairs of endpoints gives $aD_A+bD_B\subseteq D_C$. See [Sections](submission/Sections.lean) and [Chords](submission/Chords.lean).

Let $u,v$ be the maximum heights in $D_A,D_B$, and write $W_A(t)$ for the horizontal section length of $D_A$ at height $t$. For $0\le q\le1$ the sections at $qu,qv$ are nonempty intervals. Mixing left and right endpoints gives
$$
W_C(q(au+bv))\ge aW_A(qu)+bW_B(qv).
$$
Write $X=\int_0^1 W_A(qu)\,dq$ and $Y=\int_0^1 W_B(qv)\,dq$. Integrating just up to $au+bv$ in $D_C$ gives
$$
|C|\ge(au+bv)(aX+bY)\ge(a\sqrt{uX}+b\sqrt{vY})^2.
$$
The last difference is $ab(\sqrt{uY}-\sqrt{vX})^2$. Since $uX=|A|$ and $vY=|B|$, this proves the inequality including degenerate sections. See [SectionWidths](submission/SectionWidths.lean) and [BrunnPlane](submission/BrunnPlane.lean).

## Convex competitors

Every horizontal section of an admissible solid in the closed slab contains the axis point at that height. Convexity gives the required inclusion between sections. Thus $S(z)=\sqrt{|A_z|/\pi}$ is concave. Use its continuous one-sided extension from the interior, as in [Reduction](Reduction.md). Endpoint changes cannot affect the volume or the integral. Conversely any continuous nonnegative concave $S$ defines a compact convex body of revolution by the triangle inequality, with the required poles and volume $\pi\int_0^1 S^2$. See [SolidRadius](submission/SolidRadius.lean) and [Revolve](submission/Revolve.lean).

## Strict comparison at fixed area

At an interior height the field $K(z,r)$ from [Large](Large.md) strictly decreases with distance $r$ to the axis. Let $D$ be the centered disk of radius $S(z)$. Subtract the constant $K(z,S(z))$ from both section integrals. Equal areas cancel its contribution. On $D\setminus A_z$ the remaining integrand is nonnegative. On $A_z\setminus D$ it is strictly negative. Equality therefore entails $A_z\subseteq D$ up to a null set.

For pole distance $d>0$ polar integration gives
$$
2\pi\int_0^s\frac{d\,r'}{(d^2+(r')^2)^{3/2}}\,dr'
=2\pi\left(1-\frac{d}{\sqrt{d^2+s^2}}\right).
$$
The section pull before restoring $G\rho$ is bounded by $2\pi$ for either pole. The two exceptional heights have measure zero. This proves integrability and justifies Fubini. The weighted disk integral over height equals $2\pi$ times the radius objective. See [DiskIntegral](submission/DiskIntegral.lean), [DiskBest](submission/DiskBest.lean) and [BodySlices](submission/BodySlices.lean).

If the total pulls agree, equality holds on almost every section. Fubini gives inclusion up to a null set and equal finite volumes give equality up to a null set. Each compact convex body of positive volume has nonempty interior since its boundary is null. Every interior point of one lies in the other since otherwise an open ball of positive volume is missing. Taking closures proves equality of sets, including their end faces. This is [strictRearrangement](submission/Rearrange.lean).

## Conclusion

Use [radiusSolution](submission/RadiusSolution.lean) at normalized volume $V/\pi$ for the physical volume $V$. Its radius gives an admissible body. A competitor whose comparison radius differs loses strictly by radius optimality. For identical comparison radii the equality case just proved forces identical bodies. [PhysicalGravity](submission/PhysicalGravity.lean) restores the separate Newtonian integrals and the common physical factor. The belt and exterior equation pass unchanged to the maximizing body.
