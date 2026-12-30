# Fixed volume and stationary branches

The Lean result [allProfiles](submission/AllProfiles.lean) covers existence and the single-belt description for all maximizing radii at every positive volume. The [scalar proof](Tilt.md) completes uniqueness unconditionally for radii at every volume in [radiusExplicit](submission/RadiusSolution.lean). [Physical](Physical.md) proves the three-dimensional reduction in Lean.

Use $V$ here for physical volume divided by $\pi$. The definitions [size](submission/Exist.lean), [attraction](submission/Objective.lean), [Admissible](submission/RadiusCone.lean) and [BestRadius](submission/SlopeLimit.lean) give
$$
 N(R)=\int_0^1 R^2,\quad A(R)=1-\int_0^1 B(z,R(z))\,dz,\qquad
 B(z,r)=\frac{wz}{\sqrt{z^2+r^2}}+
 \frac{(1-w)(1-z)}{\sqrt{(1-z)^2+r^2}}.
$$
Radii are continuous, nonnegative and concave on the closed interval. Equality of shapes means equality there. The kernel is $K=-B_r/r$ at positive radius.

## 1. Existence

[bestExists](submission/RadiusExistence.lean) gives an optimizer for every $0<w<1$ and $V>0$ without geometric or uniqueness assumptions. For $0\le x\le y\le1$ the cone inequalities are
$$
 xR(y)\le yR(x),\qquad (1-y)R(x)\le(1-x)R(y).
$$
In particular $R(y)\ge\min(y,1-y)R(x)$ for arbitrary $x,y$. On the middle half this gives $R(x)^2\le32N(R)$. See [RadiusRatios](submission/RadiusRatios.lean). The constant suffices for compactness.

For sequences with uniformly bounded volume, extract a subsequence by compactness of the countable product of the value ranges at rational points. The two inequalities control the distance to a nearby rational value uniformly at each fixed interior point. This gives convergence on the entire open interval. See [SubRadius](submission/SubRadius.lean). The limit is concave. The quotients $R(x)/(1-x)$ and $R(x)/x$ are respectively nondecreasing and nonincreasing, which gives the finite one-sided endpoint limits by nonnegativity. The continuous extension is concave by applying interior concavity after the affine change $x\mapsto(1-s)x+s/2$ and taking $s\downarrow0$. See [EndLimits](submission/EndLimits.lean) and [CompactRadius](submission/CompactRadius.lean). Both integrals pass to the limit by domination. In particular no convergence of the original endpoint values is required. See [RadiusContinuity](submission/RadiusContinuity.lean).

## 2. Fixed-volume first variation

Set
$$
 H(R)=\int_0^1 R^2K(z,R),\qquad \mu=H(R)/N(R).
$$
[RadialLoad](submission/RadialLoad.lean) bounds the integrand by one and proves positivity of $H$ at positive volume. For an optimizer $R$ and an admissible $S$, put
$$
 T=R+\epsilon S,\qquad U=\sqrt{N(R)/N(T)}\,T,\qquad
 d_\epsilon=\frac{2\int RS+\epsilon N(S)}{2N(R)}.
$$
The [trial radius](submission/Trial.lean) is admissible and has exactly the prescribed volume. At each interior height, the supporting inequality for $B$ in the squared radius applied at $T$ and then at $U$ gives
$$
 \epsilon RS K(z,T)\le B(z,R)-B(z,T),\qquad
 2(B(z,U)-B(z,T))\le (T^2-U^2)K(z,U).
$$
Since $T^2=(1+2\epsilon d_\epsilon)U^2$ this implies
$$
 0\le RS K(z,T)\le
 \frac{B(z,R)-B(z,U)}{\epsilon}+d_\epsilon U^2K(z,U).
$$
The first term on the right has nonpositive integral by optimality. The bound proves integrability of the left side even near a pole. As $\epsilon=1/(n+1)\downarrow0$, dominated convergence for $H(U)$ and Fatou for the left side yield
$$
 \int RS K(z,R)\le \mu\int RS .
$$
See [TrialBound](submission/TrialBound.lean), [FatouBound](submission/FatouBound.lean) and [SlopeLimit](submission/SlopeLimit.lean). With $S=1$ this implies integrability of $Q=R(K-\mu)$. Equality holds with $S=R$ by definition of $\mu$. This proves [firstVariation](submission/FirstVariation.lean).

## 3. Green potential and the poles

For $P(x)=-\int Q(z)(\min(x,z)-xz)\,dz$ let $L(x)=\int_0^x zQ(z)\,dz$ and $U(x)=\int_x^1 (1-z)Q(z)\,dz$. Then
$$
 P=(x-1)L-xU,\qquad P'=L-U,\qquad P''=Q.
$$
[GreenSplit](submission/GreenSplit.lean) and [GreenSmooth](submission/GreenSmooth.lean) verify these formulas, with the derivatives taken in the interior and $L-U$ continuous on the closed interval. The cone tests imply $P\ge0$. For a positive face at zero, test both the endpoint chord $S=(1-z)R(0)$ and $R-S$, which are nonnegative and concave. Thus $\int QS=0$, giving $U(0)=0$. The other pole is identical. See [Face](submission/Face.lean).

For a zero face, if the continuous extension of $P'$ were nonzero there, Rolle's theorem and $P\ge0$ would give strict positivity on a one-sided neighborhood. By [Variation](Variation.md) and [PoleLine](submission/PoleLine.lean), $R$ would be affine there, including the pole by continuity. For distance $y$ to that pole the radius would be $sy$ with $s>0$. Its contribution to $RK$ is a positive multiple of $y^{-1}$, contradicting integrability. See [ConePole](submission/ConePole.lean) and [Clamped](submission/Clamped.lean). This eliminates the Green potential assumptions in [beltReduction](submission/BeltReduction.lean) when stationarity holds. With [oneBelt](submission/OneBelt.lean) the only extra input for the structure of all maximizers is the free curve geometry.

## 4. Penalization and the transfer back to fixed volume

At a fixed positive $\mu$, [penExists](submission/PenExist.lean) maximizes $2A(S)-\mu N(S)$ over the cone. A nondecreasing maximizing sequence has bounded volume since $A\le1$. When $\mu=H(R)/N(R)$ for a fixed-volume optimizer, the penalized optimum must have positive volume. Indeed the strict supporting inequality at $R$ against the zero radius gives $2B(z,R)+R^2K(z,R)<2B(z,0)$ throughout the interior. See [PenPositive](submission/PenPositive.lean).

A positive-volume penalized optimizer $S$ also maximizes at its own volume. Testing $tS$ and using the supporting inequality at $tS$ gives
$$
 0\le(1-t^2)\big(H(tS)-\mu N(tS)\big).
$$
Approach $1$ from both sides and use dominated convergence to identify the multiplier of $S$ with $\mu$. See [PenScale](submission/PenScale.lean). It follows that uniqueness among stationary radii at a given multiplier gives fixed-volume uniqueness. A fixed-volume maximizer must agree with the penalized one at its multiplier. Every other maximizer at the same volume then has the same penalized score. See [uniqueTransfer](submission/AllVolumes.lean).

## 5. Compactness and the first parameter of nonuniqueness

[Stationary](submission/AllVolumes.lean) means an admissible radius of positive volume satisfying all cone inequalities and the complementary equality. For $\mu_j\to\mu>0$ with multipliers bounded away from zero, sequences of stationary radii have the compactness property in Section 1 since $\mu_j N(R_j)=H(R_j)\le1$. The limit cannot be zero. For $M_j=\max R_j$ the cone test against $1$ and the tent lower bound give
$$
 M_j \int \min(z,1-z)K(z,R_j)\le \int R_j K(z,R_j)
 \le \mu_j\int R_j\le \mu_j M_j.
$$
After cancellation, Fatou at a zero limit would give integrability of a function dominating $w/z$ on $(0,1/2)$, an impossibility. For each fixed test radius use Fatou on the nonnegative kernel term, and dominated convergence on the remaining terms and radial equality. See [StationaryMass](submission/StationaryMass.lean), [NoCollapse](submission/NoCollapse.lean), [LimitTests](submission/LimitTests.lean) and [stationaryCompact](submission/StationaryClosed.lean).

The formal argument in [Branch](submission/Branch.lean) uses an infimum instead of counting all branches. Suppose some positive parameter admits distinct stationary radii. Below and at $\theta$ this is impossible when the free curve is concave. Test against the free curve itself and use strict radial decrease, as in [LowLevel](submission/LowLevel.lean). Take a sequence of bad parameters above $\theta$ approaching their infimum, and a pair of distinct radii at each. By compactness, pass to a common subsequence with stationary limits. If the infimum exceeds $\theta$, distinct limits would differ at some height. Local continuation of each to smaller multipliers, preserving separation at that height, contradicts the infimum. At $\theta$ use low-level uniqueness. Hence the two limits agree. Local isolation rules out two distinct solutions converging to that same limit.

## 6. Cap geometry from the level equation

[ImplicitSlope](submission/ImplicitSlope.lean) computes the derivative of the free radius by factoring the exact divided difference of the field in its radial variable. [LevelTangent](submission/LevelTangent.lean) differentiates the tangency equation. [JetDeriv](submission/JetDeriv.lean), [PoleDiff](submission/PoleDiff.lean) and [PairDiff](submission/PairDiff.lean) track the next two normalized derivatives. In particular $F''$ has the sign of $G_2$, at zeros $G_2'=G_3/F$, and at joint zeros $G_3'=G_4/F$. These calculations hold on the positive interior of the radius.

Call a point good when $F,U,V>0$ and $G_2<0$ with the intercepts of [Inflection](Inflection.md). Call it weakly admissible when only the radius inequality is required to be strict. By [NearAxis](submission/NearAxis.lean), a weakly admissible sequence cannot converge to zero radius at an interior height. The intercept bounds force the slope to zero there, while the two homogeneous second derivative numerators then have positive limits. [CapCont](submission/CapCont.lean) proves the resulting closure assertion. Bad points lie away from the poles locally uniformly in the parameter, by the field value at radius $\sqrt{z(1-z)}$ in [GoodWide](submission/GoodWide.lean) and [CapSheet](submission/CapSheet.lean).

[CriticalData](submission/CriticalData.lean) links the normalized quantities to the elimination certificate. At a weakly admissible joint zero of $G_2,G_3$, the intercepts are strictly positive, $G_3'<0$ and $3F^2=2z(1-z)$. The two weighted inverse cubes of distance agree. Substituting for $F^2$, one squared distance increases strictly in $z$ and the other decreases. Thus [UniqueEvent](submission/UniqueEvent.lean) gives at most one such point across all parameters for a fixed weight.

A bad point surrounded by weakly admissible points must be this exceptional event. Indeed if $G_2<0$, an intercept vanishing at a local minimum contradicts $U'=-zF''$ or $V'=(1-z)F''$. Otherwise $G_2=0$ at a local maximum, so $G_3=0$. See [GapData](submission/GapData.lean). All points are good at levels at most one. A sufficiently high level has zero radius at the center. The first bad level is attained by compactness. Every bad point there is surrounded by weakly admissible points, by taking limits from below. This locates the unique critical level $\theta$ and proves the full concavity assertion up to that level. See [Onset](submission/Onset.lean) and [CapConcave](submission/CapConcave.lean).

### Why the bad set is an interval

Assume there is a level with two bad points separated by a good point. At the infimum of such levels this separation is impossible. Otherwise the good point would persist just below, forcing all points on one side of it to be good along a sequence of lower levels. The corresponding bad point at the infimum would then be surrounded by weakly admissible points. It must be the exceptional event, which occurred at the first bad level, where there was just one bad point.

Now take levels approaching the infimum, with open intervals of good points bounded by bad endpoints. Pass to a subsequence with convergent endpoints. The limits are bad. If distinct, the whole interval between them is bad by the preceding argument, and its interior is weakly admissible by passage to the limit. This gives more than one exceptional point. See [Intact](submission/Intact.lean).

If both endpoints converge to the same point, use [GapSides](submission/GapSides.lean) and [Island](submission/Island.lean). At the left endpoint either $U=0$ or $G_2=0,G_3\le0$. At the right endpoint either $V=0$ or $G_2=0,G_3\ge0$. At a common limit, the intercept crossing signs exclude every case except the exceptional event. Both intercepts are then positive. For large indices $G_3$ must rise weakly between the endpoints, whereas its derivative is strictly negative throughout this shrinking interval by continuity. See [NoShrink](submission/NoShrink.lean) and [Unbroken](submission/Unbroken.lean).

At a point with upper support as in the problem the second derivative is nonpositive. Above threshold the point cannot be strictly between two bad points. Otherwise both intercepts stay positive nearby and $G_2$ is locally nonnegative, forcing an exceptional event at the wrong level. This proves [capsSolved](submission/CapsSolved.lean). Consequently [allProfiles](submission/AllProfiles.lean) proves existence and the one-belt assertion for **every** maximizing radius, for every weight and volume.

## 7. The separate continuation route

[radiusReduction](submission/AllProfiles.lean) combines these results with [branchResult](submission/BranchResult.lean). This optional argument uses two hypotheses absent from the proof of [pc91424](submission/PC91424.lean).

| Lean hypothesis | Hypothesis of the alternative route |
| --- | --- |
| [BackwardBranch](submission/Branch.lean) | Above threshold each stationary profile can be approximated at any specified height by stationary profiles for every sufficiently close lower parameter. |
| [LocalIsolation](submission/Branch.lean) | Two sequences of stationary radii at matching parameters above threshold, both converging in the interior to one stationary profile, cannot be distinct at every index. This includes the critical limit. |

The argument in [Uniqueness](Uniqueness.md) needs the contact, implicit-function and critical localization steps. [Tilt](Tilt.md) proves uniqueness at fixed multiplier by a different argument, bypassing both hypotheses. Both arguments use [stableIntegral](submission/BeltIntegral.lean) once its belt data have been derived. The [physical comparison](submission/PhysicalGravity.lean) uses the scalar proof.
