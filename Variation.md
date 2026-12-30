# Complementarity without curvature measures

Here is a direct alternative to the Green measure decomposition in Section 4 of [Inflection](Inflection.md). It is formalized as [straight](submission/ConeTest.lean).

Assume $R$ is continuous, nonnegative and concave on $[0,1]$. Let $Q$ be integrable, $\int QR=0$, and $\int QS\le0$ for every continuous nonnegative concave $S$. Write
$$
 G(z,c)=\min(z,c)-zc,\qquad P(c)=-\int Q(z)G(z,c)\,dz.
$$
We show that on any open interval $(l,r)$ with $P>0$ the radius is affine.

Suppose otherwise. For $p=(R(r)-R(l))/(r-l)$ put $f_p(z)=R(z)-pz$. The values at $l,r$ coincide. By concavity and nonaffinity some interior value is strictly larger, so every global maximum of $f_p$ is in $(l,r)$. Let $c$ be its leftmost global maximizer, and set $M_p=f_p(c)$. Choose $\delta>0$ and a maximizer $b$ of $f_{p+\delta}$, with maximum $M_{p+\delta}$. The two maximality inequalities imply
$$
 b\le c,\qquad \delta b\le D:=M_p-M_{p+\delta}\le\delta c.
$$
Also $b\to c$ as $\delta\downarrow0$, by compactness, uniform convergence and leftmost maximality. See [FirstPeak](submission/FirstPeak.lean).

Define
$$
 S(z)=f_{p+\delta}(\min(z,b))+ f_p(\max(z,c))+(p+D)z-M_p.
$$
The two truncated functions are concave by monotonicity on the respective sides of their maxima. See [Trim](submission/Trim.lean). Thus $S$ is continuous and concave. It has $S(0)=R(0)$ and $S(1)=R(1)$, so it is nonnegative.

On $z\le b$ we have $R-S=\delta z-Dz$ and on $z\ge c$ we have $R-S=D-Dz$. Between $b$ and $c$ we have $R-S=f_p(z)-M_{p+\delta}-Dz$. There $f_p(z)\ge f_p(b)$ and $f_p(z)\le M_{p+\delta}+\delta z$. Consequently
$$
 |R(z)-S(z)-\delta G(z,c)|\le\delta(c-b)
$$
everywhere. See [varError](submission/TrimTest.lean). By stationarity and this estimate,
$$
 0\le \int Q(R-S)\le -\delta P(c)+\delta(c-b)\int |Q|.
$$
Taking arbitrarily small $\delta$ contradicts $P(c)>0$. This proves the claim.

For the component count, [SupportCap](submission/SupportCap.lean) constructs a supporting line of $R$ at an interior positive maximum of $F-R$. [SingleBelt](submission/SingleBelt.lean) excludes two disjoint affine portions with a positive-negative-positive test each, under the outer cap conclusion from Inflection. [GapTest](submission/GapTest.lean) obtains those tests by repeated use of the mean value theorem on $P$ and $P'$. [Complement](submission/Complement.lean) finds a component from any point with $P>0$ and shows that $Q$ vanishes wherever $P$ vanishes locally. [OneBelt](submission/OneBelt.lean) gives the resulting affine interval and the exact field equation outside. [BeltReduction](submission/BeltReduction.lean) combines these statements, obtains the sign conditions from the level radius and proves the endpoint values and nonnegativity of the potential. The subsequent [fixed-volume proof](Reduction.md) derives the differential data for the potential and the first variation. [capsSolved](submission/CapsSolved.lean) supplies the geometric condition on the free curve.
