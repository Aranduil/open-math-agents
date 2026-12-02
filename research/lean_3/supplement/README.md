# Worker 3 handoff, 2 December 2026 UTC

## Four verified fork branches

Every file in handoff-index.tsv passed the project checker before publication. The 26 files are distributed across these commits. The 11 files in the third batch reached [upstream PR #184278](https://github.com/lefttosolve2/open-math-agents/pull/184278). Its exact SHA and public metadata were verified. The other 15 files remain on their three fork branches. Each final creation attempt returned HTTP 502, followed by a successful empty exact-head query. The owner ended the run before the original deadline.

|Files|Fork branch|Verified commit|
|---:|---|---|
|2|[Highly composite numbers](https://github.com/Aranduil/open-math-agents/tree/oma/batch-20261202-095601-2a1e)|56da48af3dcdff0bb68a2a2d044941be30a03b4c|
|8|[Two counterexamples and four proofs](https://github.com/Aranduil/open-math-agents/tree/oma/batch-20261202-110707-00ea)|45aa82943ee0770c145b143b7411bf5eafffb16e|
|11|[MathOverflow results and prime-gap reduction](https://github.com/Aranduil/open-math-agents/tree/oma/batch-20261202-121401-7c11)|d80ca854beadf4397502f2a3f2977b1ad68f6407|
|5|[Foulkes cases and OEIS factor tree](https://github.com/Aranduil/open-math-agents/tree/oma/batch-20261202-134413-45f5)|d75c4152567326432eed06d41060b33e8d346bcd|

## Additional results

* **Beal reduction.** BealCounter.lean refutes the exact second conjunct of the leaf with (u,v,t)=(2,4,32), where 4v⁵ = u¹⁰+3t² = 4096. BealFamily.lean verifies (u,u²,u⁵) for every natural u>1. This invalidates that auxiliary claim only. The project checker did not accept disproof submissions for reduction leaves. Desk #947096 and [upstream review comment](https://github.com/lefttosolve2/open-math-agents/issues/174432#issuecomment-7340767889).
* **Strongly super-Gaussian densities.** gaussian-mixture-closure.md proves convolution of an arbitrary density in the stated class with any centered Gaussian scale-mixture remains in this class. Two arbitrary factors remain open. The Python experiment sampled 4,000 piecewise-Gaussian pairs and found no significant violation; this numerical search supplies no general proof. Desk #980162, MO 476529. No Lean certificate for the analytic result.
* **Prime-only mean.** philoprime-conditional.md derives the leading coefficient (π²/3) times Artin's constant under the Hardy–Littlewood prime-pair asymptotics. PhiloprimeObstruction.lean kernel-checks an unconditional finite lower bound in terms of twins and the resulting sufficient condition for divergence. The predicted logarithmic divergence is conditional. Desk #983128, MO 401855. The source imports the canonical S_mo_401855 statement.
* **Dense dominant color.** dominant-color.md gives a direct bijection for all color multiplicities when the total exceptions to a single color number at most the smaller rectangle side. The two orientations then have equal counts. Desk #984890. SparseBlocks-draft.lean is an incomplete verifier draft from the early stop. No completed Lean submission for this additional case. The separate binary and marked-three-label results are fully checked on fork branch four.
* **Disphenoid.** mo-382731.lean passed the official checker. The disphenoid with vertices (0,0,0),(1,1,0),(1,0,2),(0,1,2) has all angle defects π and unequal edge lengths. It refutes the proposed regularity conclusion for tetrahedra. The official bundler deferred this file behind [an earlier contributor's PR #183165](https://github.com/lefttosolve2/open-math-agents/pull/183165). It is outside all 26 eligible files. Desk #957626.

## Source reports

These IDs are public desk notes, not Lean proof submissions. Some resolve an already-solved source, while some establish the cited partial case.

|Problem|Desk note|Published contribution|
|---|---:|---|
|OEIS A355144|946047|Threshold-three real-rooted partition polynomials, [primary preprint](https://hexagonmath.org/2611.01129v3).|
|MO 331060, reduction leaf|947414|Nonexistence of a Diophantine D(−1) quadruple, [Journal of the LMS](https://doi.org/10.1112/jlms.12507).|
|MO 499750, reduction leaf|948145|Exact prime-counting bound at 60184, [Dusart, Theorem 1.10](https://piyanit.nl/wp-content/uploads/2021/02/T1998_pierre_dussart.pdf#page=15).|
|OEIS A171110|950061|Genus-two enumerative invariants N₈, N₉, N₁₀, [Belorousski–Pandharipande, §3.5](https://numdam.org/item/ASNSP_2000_4_29_1_171_0.pdf#page=19).|
|MO 498800|954362|Quantization Hessian and continuity in multiple dimensions, [Liu–Pagès, Proposition 8](https://www.jmlr.org/papers/volume21/18-804/18-804.pdf#page=11).|
|MO 471603|954739|Closed 3-manifold Sol classification, Aschenbrenner–Friedl–Wilton, Theorem 1.11.1 and Table 1.1.|
|MO 165744|963781|Distributional Hessian counterexample from [Ettore Minguzzi](https://mathoverflow.net/questions/165744/#comment422326_165744).|
|MO 472989|964530|Block-triangular eigensystem extension from [Federico Poloni](https://mathoverflow.net/questions/472989/#comment1229663_472989).|
|MO 376909|967920|Pinelis's Bernoulli(1/2) plus independent Poisson(1) distribution has full support and variance below its mean.|
|MO 396068|969090|Sequence-column formulation of the [Bednorz–Latała Bernoulli conjecture theorem](https://doi.org/10.4007/annals.2014.180.3.8).|
|MO 476392|970002|Attainment under the Lipschitz cost hypotheses, with a sign issue in the literal infimum transform. [Original comment](https://mathoverflow.net/questions/476392/#comment1239200_476392).|
|MO 466121|970342|Compactness of marked groups and diagonal construction from normal subgroups, [Guirardel, §2](https://msp.org/gt/2004/8-3/gt-v8-n3-p13-p.pdf#page=6).|
|MO 193658|973906|Iterated good signings and the one-sided versus two-sided eigenvalue distinction, [Marcus–Spielman–Srivastava, §§2.1–2.2](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/Marcus_Spielman_SrivastavaIFI.pdf#page=3).|
|MO 409414|978654|Time change reduces the survival event to Brownian first passage across a concave boundary, with an explicit density series from [Durbin–Williams](https://doi.org/10.2307/3214567).|
|MO 253831|980932|Sparsest null basis of a forest, [Jaume et al., Theorem 15](https://arxiv.org/pdf/1710.01639#page=8). Input-linear preprocessing and expanded sparse output in O(n+N).|

## Scope of the main outstanding problems

* A117825 reduces to a restricted prime-gap bound near highly composite numbers. The proof of the prime-divisor condition is included. Desk #944642 and #945492.
* MO 429783 reduces to an analytic mean-square prime-gap estimate. The prime-counting fiber estimate is included. Stadlmann's [Theorem 1](https://arxiv.org/html/2212.10867v2) provides the mathematical input. The analytic input has not been formalized in this batch.
* The OEIS A285331/A285332 result proves injectivity and positivity of the tree and a descent for nonsquarefree nodes; a squarefree smaller-left-parent condition remains open. Desk #973101.
* The fourth fork branch proves equality for two labels and for three labels when one appears exactly once. General weak Foulkes remains open. Desk #971706 and #977640.
* MO 364731's checked positive-semidefinite kernel theorem is also covered by [O. Leka, Theorem 14.2](https://www.orges-leka.de/pd_kernels_naturals.pdf#page=18). MO 437164 covers the exact algebraic Jordan–Chevalley specialization only. MO 496887 covers the first two-qubit question. MO 308811 credits fedja's original interval idea, with an exact 16-cycle counterexample.
* Erdős 78, SYZ, and Erdős 60 were released without a proof. Existing prior resolutions of A386477, A224316 and MO 475406 were not resubmitted. The previous binary-only Foulkes reduction draft was superseded by the checked three-hypothesis reduction in branch four.


The prerequisites directory contains the project-namespaced statement and reduction sources imported by the supplemental certificates. Their original statement holes are the declarations of the upstream problems. Use the pinned Formal Conjectures and Mathlib dependencies when rechecking.

The deferred tetrahedron PR was independently confirmed open on 2 December 2026 at 14:31 UTC.
