#set document(
  title: "Quantum Catalytic Logspace Dichotomies, Adaptive Collapse to DQC₁, and Permuted ROBP Width Thresholds for White-Box Forrelation",
  author: "Ember Arlynx",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.95in, y: 0.95in),
  numbering: "1",
)

#set text(
  font: "New Computer Modern",
  size: 10.1pt,
)

#set par(
  justify: true,
  leading: 0.59em,
)

#set heading(numbering: "1.1")

#let tensor = $⊗$
#let ket(x) = $|#x chevron.r$
#let bra(x) = $chevron.l #x|$
#let ip(x, y) = $chevron.l #x | #y chevron.r$
#let ffall(x, r) = $#x^(underline(#r))$
#let thmcounter = counter("thm")

#let thmbox(kind, title, body) = block(
  width: 100%,
  inset: (x: 10pt, y: 7.5pt),
  stroke: (left: 2pt + luma(70)),
  fill: luma(248),
  above: 0.85em,
  below: 0.85em,
)[
  #thmcounter.step()
  *#kind #context thmcounter.display()#if title != none [ (#title)].* #body
]

#let theorem(title: none, body) = thmbox("Theorem", title, body)
#let lemma(title: none, body) = thmbox("Lemma", title, body)
#let proposition(title: none, body) = thmbox("Proposition", title, body)
#let corollary(title: none, body) = thmbox("Corollary", title, body)
#let definition(title: none, body) = thmbox("Definition", title, body)
#let remark(title: none, body) = block(
  width: 100%,
  above: 0.65em,
  below: 0.65em,
)[
  *Remark#if title != none [ (#title)].* #body
]
#let proof(body) = block(
  width: 100%,
  above: 0.45em,
  below: 0.85em,
)[
  _Proof._ #body #h(1fr) $square$
]
#let thmref(kind, lbl, part: "") = context [#kind #thmcounter.at(lbl).first()#part]

#align(center)[
  #text(size: 15.0pt, weight: "bold")[
    Quantum Catalytic Logspace Dichotomies, Adaptive Collapse to $"DQC"_1$,\
    and Permuted ROBP Width Thresholds for White-Box Forrelation
  ]
  #v(0.55em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.2em)
  #text(size: 9.3pt, fill: luma(90))[December 2026 · companion Lean 4 & Rust developments: `lean/PvPCore`, `lean-bridge/PvPBridge`, `rust/`]
]

#v(0.65em)

#block(
  inset: (x: 16pt, y: 9.5pt),
  fill: luma(246),
  radius: 3pt,
)[
  *Abstract.* Buhrman, Folkertsma, Mertz, Speelman, Strelchuk, Subramanian, and Tupker @BFM25 introduced quantum catalytic logspace ($"QCL"$, $"BQCL"$), showed that unitary quantum catalytic logspace $"BQ"_"U" "CL"$ and classical $"CL"$ lie in Knill and Laflamme's one-clean-qubit class $"DQC"_1$ @KL98, and posed several open questions: whether $"CL"$ embeds into $"QCL"$, whether small restoration errors strictly enlarge quantum catalytic power, whether $"BQCL"$ with _adaptive intermediate measurements_ still collapses into $"DQC"_1$ (their Open Problem 4), and how catalytic memory interacts with low-depth formulas. In parallel, Girish and Servedio @GS26 and Canonne, Chen, and Mestre @CCM26 initiated white-box and extremal Forrelation. We establish three groups of results, together with machine-checked algebraic, query, and matrix-spectral cores in Lean 4 and zero-dependency Rust verifiers:

  + *Heavy-tail $"CL"$ vs. $"QCL"$ dichotomy.* Every variable-time reversible catalytic polynomial-time language embeds into exact unitary quantum catalytic logspace ($"RCLP" subset.eq "EQ"_"U" "CL"$), non-uniformly $"CL"\/"poly" = "CNL"\/"poly" = "CPrL"\/"poly" subset.eq "EQ"_"U" "CL"\/"poly"$, and almost-everywhere hardness $"DSPACE"(O(n)) subset.eq.not "i.o.-SIZE"(2^(epsilon n))$ implies $"CL" = "CNL" = "CPrL" subset.eq "EQ"_"U" "CL"$. Conversely, in the in-place catalytic-oracle model, an explicit bipartite-matching involution oracle $O = (O_"ans", Pi)$ witnesses $"CL"^O subset.eq.not "QCL"^O$ and $"EQ"_"U" "CL"_(2^(-Omega(n)))^O subset.eq.not "QCL"^O$ simultaneously via a three-peel falling-factorial polynomial bound composed with relativized $"QCL"^O subset.eq "EQP"^O$ halting rigidity. For basis scrambling, every $c$-qubit Clifford ($c >= 4$) admits an adversarially chosen stabilizer pair of support density $<= 2^(1 - floor(c\/2))$ that it fails to scramble ($norm(Pi_B C Pi_B)_"op" = 1$), whereas a Haar-random oracle $V$ achieves $"CL" subset.eq "EQ"_"U" "CL"_(2^(-Omega(n)))^V$ via Bennett-uncomputed @Ben89 Chebyshev QSVT @GSLW19.
  + *Adaptive $"BQCL"$ collapse to $"DQC"_1$ (@BFM25[Open Problem 4]) and catalytic formulas.* Extending @BFM25[Thm. 4] from unitary circuits to general adaptive intermediate measurements and EPR restoration error, we prove $"QCL" subset.eq "BQCL" subset.eq "BQCL"_("EPR", epsilon) subset.eq "DQC"_1$ for every $0 <= epsilon < 1\/12$. Although unreachable-branch cooling inflates the multi-step clock condition number to $kappa(A) = 2^(Omega(c))$, each $O(log n)$-clean-qubit step has Liouville norm $"poly"(n)$ and the universal CPTP Choi–Frobenius bound $norm(M_Phi)_F^2 <= 4^(s + c)$ cancels the $4^c$ doubled-catalyst trace factor identically inside a Binomial–Chebyshev coin Szegedy walk @Sze04, landing in $"DQC"_(O(log n)) = "DQC"_1$ @SJ08. Relative to a classical Boolean Dual-Subspace oracle, $"QNC"^(0, O) subset.eq.not "DQC"_1^O union "BQCL"_("EPR", epsilon)^O$. On constant-register formulas, determinant-center rigidity locks single-wire $"GL"(d)$ commutators to $d$-th roots of unity, two qudits over $FF_4$ ($16 < 64$ states) evaluate arbitrary $FF_4$-formulas catalytically, and 1-wire Clifford+$T$ commutator trees implement $"NC"^1$ phase kickback $[U_"tree" (x), Z] = (-1)^(f(x)) I_2$ (complementing @Bar89 @AMP02 @FMSS26).
  + *Permuted ROBP width & arity thresholds ($w^*_"count" = 3 < w^*_"bent" = 4$; 3-perm vs. 4-perm $k = 4$) and white-box extremal cryptanalysis.* For permuted ROBP 2-Forrelation: width $2$ has exact CP-rank $<= N + 1$; width $(3, 3)$ jumps to $"GapP"$-complete even varying only $pi in S_N$, _yet_ an exact $11\/4 < 2 sqrt(2)$ three-step coupled $L_1$-contraction bound proves $|Phi(f, g)| <= (36\/7)(121\/128)^(floor(N\/3)\/2)$ against _every_ Boolean $g$ and rules out width-$3$ bent ROBPs for all $N >= 3$; and width $4$ hits bent witnesses ($|Phi| = 1$) and `Scaled-PromiseBQP`-hardness. Across arity $k$, quadratic-form prefix-marginal importance sampling @VdN11 @SVdN13 places poly-width $k in {2, 3}$ and _3-permutation_ $k = 4$ estimation in $"PromiseBPP"$, whereas _4-permutation_ $k = 4$ at width $4$ embeds scale-$1$ bipartite cubic $"IQP"$ (`#P`-hard @BJS11) and poly-$k$ width-$>= 2$ is $"PromiseBQP"$-complete. For `WB-ExtForr`, single-point collapse solves any poly-width ROBP in $"P"$; `LinearChain-DicksonArf` ($O(n^(d+1))$ on @GS26 ANFs), `Corank2-KernelRankHarvest` ($O(n^4)$ on @CCM26 Gold-APN $cal(M)^sharp$), $"GL"(n, FF_2)$-covariant extended derivations (breaking scrambled Dillon $cal(P S)_("ap")$ spreads), and Frobenius-truncated $J_2 (n)$ `[2]`-Lie $FF_4$-even projections (breaking symbolic degree-$4$ Kasami $k = 3$ up to non-normal $n = 22$ @CDDL06 in $O(n^5)$ time) shift the polynomial-size frontier to opaque $"P/poly"$ circuits (such as degree-$n\/2$ Payne hyperovals @Payne85).
]

= Introduction

Catalytic computation @BCK14 equips a space-bounded machine having $s = O(log n)$ clean work bits with an auxiliary $c_"cat" = "poly"(n)$-bit _catalytic_ memory initialized to an arbitrary unknown string $tau in {0, 1}^(c_"cat")$ that must be restored verbatim upon halting. Classically, catalytic logspace $"CL"$ contains logspace-uniform $"TC"^1$ @BCK14, collapses nondeterministic and randomized variants ($"CNL" = "CPrL" = "CL"$) @KMPS25, and drives recent advances in tree evaluation @CM24 and space-efficient linear algebra @CDS26.

Buhrman et al. @BFM25 defined the quantum classes $"QCL"$ (exact acceptance and exact restoration on all mixed/entangled catalyst states) and $"BQCL"$ (bounded error $[0, 1\/3] union [2\/3, 1]$ with adaptive intermediate measurements), proving $"QCL" subset.eq "EQP"$, $"BQ"_"U" "CL" subset.eq "DQC"_1$ (@BFM25[Thm. 4]), and $"CL" subset.eq "DQC"_1$ (@BFM25[Thm. 5]). Four structural questions remained open:
+ *$"CL"$ versus $"QCL"$ and small restoration errors (@BFM25[§1.4, fn. 1, §5.1]):* Classical $"CL"$ machines halt in expected time $2^(O(s)) = "poly"(n)$ across $tau in {0, 1}^(c_"cat")$, while up to $2^(c_"cat")\/"poly"(n)$ "bad" strings stall for $2^(Omega(c_"cat"))$ steps. Can $"CL"$ be simulated coherently in $"QCL"$, and does allowing $2^(-Omega(n))$ catalyst error strictly boost quantum catalytic power?
+ *Adaptive $"BQCL"$ versus $"DQC"_1$ (@BFM25[Open Problem 4]):* While unitary $"BQ"_"U" "CL"$ embeds directly into $"DQC"_1$, adaptive intermediate measurements and clean-qubit resets induce non-unital CPTP channels. Does general $"BQCL"$ still collapse into $"DQC"_1$?
+ *Shallow quantum parallelism and constant-register catalytic formulas (@BFM25[§5.1], @FMSS26):* Can $"QNC"^0$ be simulated in $"BQCL"$ relative to classical oracles, and how few registers suffice for exact arithmetic and Boolean formula catalysis?
+ *White-box and permuted ROBP Forrelation (@AA15, @GS26, @CCM26):* How does the complexity of 2-Forrelation vary with read-once branching program (ROBP) width under wire permutations, and do expanded-ANF Maiorana–McFarland extremal Forrelation families resist polynomial-time white-box attacks?

*Model definitions.* Let $D_s = 2^s$ ($s = O(log n)$) and $D_c = 2^(c_"cat")$ ($c_"cat" = "poly"(n)$).
- *Unitary catalytic classes ($"EQ"_"U" "CL"_epsilon$, $"BQ"_"U" "CL"_epsilon$):* Logspace-uniform $"poly"(n)$-size unitary circuits $U_x$ on $ket(0)_"out" ket(0^s)_"clean" ket(Psi)_(C R)$ such that for every input $x$ and every state $ket(Psi)_(C R)$ entangled with an arbitrary reference $R$: (for $"EQ"_"U" "CL"_epsilon$) $norm((U_x tensor I_R) ket(0)_"out" ket(0^s)_"clean" ket(Psi)_(C R) - ket(f(x))_"out" ket(0^s)_"clean" ket(Psi)_(C R))_2 <= epsilon$ (with $"EQ"_"U" "CL" := "EQ"_"U" "CL"_0 subset.eq "QCL"$); or (for $"BQ"_"U" "CL"_epsilon$) trace-norm catalyst disturbance $<= epsilon$ and output acceptance in $[0, 1\/3] union [2\/3, 1]$.
- *Adaptive EPR-catalytic logspace ($"BQCL"_("EPR", epsilon)$):* Logspace-uniform $T = "poly"(n)$-step CPTP circuits $Phi_x = cal(E)_(x, T) compose dots.c compose cal(E)_(x, 1)$ on $cal(H)_s tensor cal(H)_c$ (built from 1- and 2-qubit unitaries and computational-basis measurements/resets on $cal(H)_s$) such that on the maximally entangled catalyst $ket(Phi^+)_(C R) = D_c^(-1\/2) sum_(tau) ket(tau)_C ket(tau)_R$, there exists a clean-register density matrix $eta_x$ satisfying
  $ norm((Phi_x tensor "Id"_R)(ket(0^s)bra(0^s) tensor ket(Phi^+)bra(Phi^+)_(C R)) - eta_x tensor ket(Phi^+)bra(Phi^+)_(C R))_1 <= epsilon $
  with acceptance probability $p_"acc" (eta_x) := "Tr"(Pi_1^((s)) eta_x) >= 2\/3$ on YES and $<= 1\/3$ on NO. By linearity on $ket(Phi^+)_(C R)$, exact catalyst restoration on all catalyst states (@BFM25) implies $"QCL" subset.eq "BQCL" subset.eq "BQCL"_("EPR", 0) subset.eq "BQCL"_("EPR", epsilon)$.
- *Variable-time reversible catalytic polynomial time ($"RCLP"$):* Languages decided by deterministic _reversible_ catalytic logspace machines ($s = O(log n)$ clean bits, $c_"cat" = "poly"(n)$ catalytic bits, configuration in-degree $<= 1$) whose halting time $1 <= T(x, tau) <= T_"max" (n) = "poly"(n)$ may vary arbitrarily with $tau$ while restoring $tau$ upon halting.

= Heavy-Tail $"CL"$ vs. $"QCL"$ Dichotomy and Oracle Separations <sec:cl-qcl>

== Half-Edge Euler–Kac Reversibilization and $"RCLP" subset.eq "EQ"_"U" "CL"$

Let $M$ be a deterministic $"CL"$ machine on $x in {0, 1}^n$ with $S = 2^(s(n)) = "poly"(n)$ clean states and $C = 2^(c_"cat" (n))$ catalytic states. Because $M$ restores $tau$ upon halting, halting trajectories from distinct $(0^s, tau)$ are vertex-disjoint directed trees rooted at halting configurations $R_"root"$, while unreachable "Garden-of-Eden" components may have bounded in-degree $D_"max"$ (for standard 1-step tape updates on $O(log n)$ clean bits and $O(1)$ scanned catalytic cells, $D_"max" <= "poly"(n)$). We adapt Lange–McKenzie–Tapp @LMT00 via half-edge rotation systems:

#lemma(title: [Half-edge `LMT00` @LMT00 reversibilization and Euler–Kac tail])[
  Equip each configuration $v in V$ ($|V| = S C$) of out-degree $<= 1$ and in-degree $d_"in" (v) <= D_"max"$ with ports $[0, D_"max"]$: port $0$ for the outgoing edge (self-looping at roots) and ports $1, dots, d_"in" (v)$ for incoming edges (unused ports self-looping). Let $alpha$ swap active edge endpoints and $rho$ cycle active ports modulo $d_"in" (v) + 1$. Then $Phi_"LMT" := rho compose alpha$ is an explicit bijection whose active darts inject into $2 S C$ slots independently of $D_"max"$. For every initial dart $(0^s, tau; 0)$ whose component reaches a root, the first root-arrival time $t(x, tau)$ satisfies
  $ sum_(tau in {0, 1}^(c_"cat")) t(x, tau) <= 2 S C, quad "and for all " K >= 1, quad K dot |{tau : t(x, tau) >= 2 K S}| <= C. $
  When $M$ is reversible ($D_"max" = 1$), $Phi_"LMT"$ walks the forward path directly, reaching root port $1$ at exact step $t(x, tau) = T(x, tau)$ (`PvPCore.lmt00_reversible_exact_hit_time`).
] <lem:lmt>

#proof[
  Since $alpha^2 = "id"$ and $rho$ permutes $[0, d_"in" (v)]$ cyclically, $Phi_"LMT"$ is a bijection (`PvPCore.lmt00_phi_bijective`), and compiling any concrete deterministic halting catalytic machine $M$ via `M.toLMTGraph` unconditionally guarantees first-hit root arrival by subtree-height induction with $sum_tau t_"Euler" (tau) <= 2 S C$ (`PvPCore.concrete_det_cat_machine_kac_and_lmt_graph`). Each vertex has out-degree $<= 1$, so $G_x$ has $<= S C$ directed edges and $<= 2 S C$ active half-edges. Disjointness of distinct-$tau$ halting trees partitions their pre-root Euler segments inside those $2 S C$ darts (`PvPCore.lmt00_euler_kac_sum_le`), yielding the Markov bound (`PvPCore.lmt00_markov_slow_le`).
]

To run variable-time trajectories $(d_0 (tau)) |->^(t(x, tau)) d_"root" (tau)$ inside a fixed-horizon unitary circuit without modular-clock collisions at the root, we define the four-case _collision-free stall bijection_ $S_x$ on $V_"dart" times [0, T_"cut"]$ (`PvPCore.stallStep`, `HeavyTailQCL.lean`):
$ S_x (d, k) := cases(
  (d, k + 1) & "if " d in R_"root" " and " k < T_"cut",
  (Phi_"LMT" (d), 0) & "if " d in R_"root" " and " k = T_"cut",
  (Phi_"LMT" (d), 0) & "if " d in.not R_"root" " and " k = 0,
  (d, k) & "if " d in.not R_"root" " and " k > 0.
) $
Because non-root darts advance only at clock $k = 0$ (and remain fixed for $k > 0$), $(Phi_"LMT" (d), 0)$ arises uniquely from $(d, T_"cut")$ when $d in R_"root"$ and from $(d, 0)$ when $d in.not R_"root"$, making $S_x$ an explicit bijection (`PvPCore.stallStep_bijective`) that maps $(d_0 (tau), 0)$ after $T_"cut"$ steps to $(d_"root" (tau), T_"cut" - t(x, tau)) in R_"root" times [0, T_"cut"]$ iff $t(x, tau) <= T_"cut"$.

#theorem(title: [$"RCLP" subset.eq "EQ"_"U" "CL"$ and shift-counter $"CL"$ reductions])[
  + *Variable-time reversible collapse:* $"RCLP" subset.eq "EQ"_"U" "CL"$ unconditionally with exact $0$ error on all entangled $ket(Psi)_(C R)$.
  + *Non-uniform collapse:* $"CL"\/"poly" = "CNL"\/"poly" = "CPrL"\/"poly" subset.eq "EQ"_"U" "CL"\/"poly"$ using $L_"sh" = n + c_"cat" + 1$ advice shift masks in ${0, 1}^(c_"cat")$.
  + *Almost-everywhere derandomization:* If $"DSPACE"(O(n)) subset.eq.not "i.o.-SIZE"(2^(epsilon n))$ for some $epsilon > 0$, then $"CL" = "CNL" = "CPrL" subset.eq "EQ"_"U" "CL"$ in the $"SPACE"[O(log n)]$-uniform circuit model.
] <thm:cl-collapse>

#proof[
  Set $B_x := {tau : t(x, tau) > T_"cut"}$ and define the _Truncated Bennett Probe_ @Ben89 $P_(x, T_"cut") := (I_"hit" tensor U_(x, T_"cut")^dagger) dot "CCNOT"_("atRoot", "ans" -> "hit") dot (I_"hit" tensor U_(x, T_"cut"))$, where $U_(x, T_"cut")$ compiles $S_x^(T_"cut")$. Because $U_(x, T_"cut")^dagger$ inverts $S_x^(T_"cut")$ on _every_ computational basis branch—including unhalted branches $tau in B_x$ where `atRoot` is false—$P_(x, T_"cut")$ acts diagonally (`PvPCore.truncated_bennett_probe_exact_epr`):
  $ P_(x, T_"cut") ket(b)_"hit" ket(0)_"clean" ket(tau)_C = ket(b xor (f(x) and [tau in.not B_x]))_"hit" ket(0)_"clean" ket(tau)_C. $
  At $T_"cut" = T_"max" (n)$ ($B_x = emptyset$), $P_(x, T_"max")$ decides $"RCLP"$ with zero EPR error (`PvPCore.variable_halting_rclp_in_equ_cl`, `PvPBridge.complex_hilbert_rclp_in_equ_cl`), and compiles down to elementary `{pauliX, cnot, toffoli}` `PvPCore.CircuitCode` gate lists (`0` Hadamards) with explicit polynomial gate bounds (`PvPCore.compiled_rclp_evalCircuitMat_exact`).

  For $"CL"$ ($= "CNL" = "CPrL"$ @KMPS25), take $T_"cut" = 4 S$ so $|B_x| <= 2^(c_"cat")\/2$. Constructive greedy halving (`PvPCore.exists_shift_cover_constructive`) yields $L_"sh" = n + c_"cat" + 1$ shifts $r_1, dots, r_(L_"sh") in {0, 1}^(c_"cat")$ hitting $overline(B_x)$ at least once for every $(x, tau)$. Sweeping $j = 1, dots, L_"sh"$ with $X(r_j)$-conjugated probes increments an $O(log L_"sh")$-qubit clean counter $"cnt"$ to $f(x) dot N(x, tau)$ ($N(x, tau) >= 1$); flipping $"out"$ on $["cnt" != 0]$ decouples $"out" = f(x)$ from $tau$, and reversing the sweep restores $"cnt" = 0$ and $ket(Psi)_(C R)$ (`PvPCore.compiled_lmt00_cl_poly_realizesCatalytic`), giving (2). For (3), at $T_"cut" = 8 S$ ($|B_x| <= 2^(c_"cat")\/4$), for each fixed $(x, tau)$ the predicate $r |-> [tau xor r in.not B_x]$ is evaluated by simulating $8 S = "poly"(n)$ steps of $Phi_"LMT"$, i.e., by a Boolean circuit of size $"poly"(n)$ in $r$; under $"DSPACE"(O(n)) subset.eq.not "i.o.-SIZE"(2^(epsilon n))$, the logspace Nisan–Wigderson / Impagliazzo–Wigderson / Klivans–van Melkebeek generator @NW94 @IW97 @KvM02 outputs $L_"sh" = "poly"(n)$ pseudorandom shifts hitting $overline(B_x)$ for every $tau$, discharging the hitting-set hypothesis of `PvPCore.compiled_hsg_derandomizes_cl_to_equ_cl`.
]

== Simultaneous In-Place Relativized Separation: $"CL"^O subset.eq.not "QCL"^O$ and $"EQ"_"U" "CL"_(2^(-Omega(n)))^O subset.eq.not "QCL"^O$

We consider the _in-place catalytic oracle model_, in which an oracle slice provides reversible/unitary gates acting directly on the $c_"cat"$-qubit catalytic register (and a $2$-bit clean answer register). For each $n >= 1$, set $c_"cat" = 4 n$ ($D_c = 2^(4 n)$) and partition ${0, 1}^(4 n) = U union.sq S_n$ into $S_n := {0, 1}^n times {0^(3 n)}$ ($M = 2^n$) and $U := {0, 1}^(4 n) without S_n$ ($N_0 = 2^(4 n) - 2^n > M$). A valid slice $O_n = (B'_n, phi_n, b_"ans")$ picks $b_"ans" in {0, 1}$, $B'_n subset.eq U$ of size $k <= M$, and an injection $phi_n : B'_n arrow.hook S_n$, exposing two involutive unitaries:
+ *Partial answer gate $U_(O_"ans")$:* on $tau in U without B'_n$, XORs $(1, b_"ans")$ into the 2-bit answer register; on $tau in B_n := S_n union B'_n$, acts as the identity ($bot$).
+ *Compression involution $U_Pi$:* swaps each $u in B'_n$ with $phi_n (u) in S_n$ and fixes all other strings ($U_Pi^2 = I$).

#lemma(title: "Three-peel bipartite-matching falling-factorial lower bound")[
  Let $cal(A)$ be any $T$-query unitary quantum algorithm making interleaved calls to $U_(O_"ans")$ and $U_Pi$. For $0 <= k <= M < N_0$ and $z in {0, 1}$, let $p_z (k)$ be the uniform average acceptance probability of $cal(A)$ over size-$k$ matchings $(B'_n, phi_n)$ with $b_"ans" = z$. Then $Delta(k) := p_1 (k) - p_0 (k)$ is a polynomial in $k$ of degree $<= 2 T$ satisfying $Delta(N_0) = 0$. If $cal(A)$ decides $b_"ans"$ with zero error across $k in {0, dots, M}$, then $2 T >= M + 1 = 2^n + 1$.
] <lem:ffall>

#proof[
  Matrix entries of $U_(O_"ans")$ and $U_Pi$ are affine-linear in $X_(u, s) = bold(1)[Pi(u) = s]$, $F_u = bold(1)[u in.not B'_n]$, and $G_s = bold(1)[Pi(s) = s]$, with every $b_"ans"$-dependent entry carrying a factor $F_u$ (`PvPCore.mixedAlgDiffSymPoly_spec`). Expanding $|psi_1|^2 - |psi_0|^2$, deduplicating idempotents, and pruning contradictory literals (`PvPCore.pruneSymMonomial_spec`) writes $Delta(k)$ as a linear combination of clean disjoint monomials $m$ with $a$ matched pairs, $b >= 1$ unmatched $U$-vertices, and $c$ unmatched $S_n$-vertices satisfying $a + b + c <= 2 T$, $a + b <= N_0$, and $a + c <= M$ (eliminating every term where $a + b > N_0$ or $a + c > M$ since $k <= M < N_0$). A three-stage peeling bijection (`PvPCore.cleanMonomial_matching_count_eq`) gives, with nonzero denominators $ffall(N_0, a + b) ffall(M, a + c) > 0$,
  $ EE_k [m] = (ffall(k, a) dot ffall((N_0 - k), b) dot ffall((M - k), c)) / (ffall(N_0, a + b) dot ffall(M, a + c)), $
  which has degree $a + b + c <= 2 T$ and vanishes at $k = N_0$ because $b >= 1$. Exactness on $k = 0, dots, M$ gives $Delta(k) - 1 = 0$ at $M + 1$ points while $Delta(N_0) - 1 = -1 != 0$, forcing $2 T >= M + 1$ (`PvPCore.no_T_query_mixed_eqp_alg_solves_oracleSlice`).
]

#theorem(title: [Simultaneous separation $"CL"^O subset.eq.not "QCL"^O$ and $"EQ"_"U" "CL"_(2^(-Omega(n)))^O subset.eq.not "QCL"^O$])[
  In the in-place catalytic oracle model, per-slice bounds and standard sparse diagonalization over input lengths $n >= 2$ yield $O = {(O_("ans", n), Pi_n)}$ and $L(O) = {1^n : b_("ans", n) = 1}$ such that:
  + $L(O) in "CL"^O$ ($O(log n)$ clean bits, $4 n$ catalytic bits, $O(1)$ expected queries and $2^n + O(1)$ worst-case queries, exact restoration on all $2^(4 n)$ strings);
  + $L(O) in.not "EQP"^O$, and hence $L(O) in.not "QCL"^O$;
  + $L(O) in "EQ"_"U" "CL"_(2^(-Omega(n)))^O$ (using $O(n)$ calls to $U_(O_"ans")$ and $H^(tensor 4 n)$ alone).
] <thm:oracle-sep>

#proof[
  For (1), query $O_"ans" (tau)$; if non-$bot$ (probability $>= 1 - 2^(1 - 3 n)$), halt immediately ($1$ query). Otherwise $tau in B_n$: test $tau in S_n$ (`compressed = 0`) or apply $tau <- Pi_n (tau) in S_n$ (`compressed = 1`) to expose $(y, 0^(3 n))$, scan $(y, r, 0^(2 n - 1))$ for $r = 1, dots, 2^n + 1$ until $O_"ans" != bot$ (pigeonhole against $|B'_n| <= 2^n$), uncompute $r$ to $0$, and reapply $Pi_n$ if `compressed = 1` (`PvPCore.cl_oracle_alg_correct_and_restores`; moreover, the oracle-blind 1-query-per-step reversible machine `PvPCore.clStepwiseOracleMachine` achieves clean dimension $D_s = 16$, $sum_tau T(tau) <= 3(N_0 + M)$, and refutes every `OracleQCLMachine` of the same clean dimension $16$ for $n >= 5$, `PvPCore.stepwise_cl_vs_qcl_same_clean_dim_separation`).

  For (2), any stepwise $"QCL"^O$ machine with $D_s = 2^s$ clean states restoring every pure (or single-EPR) catalyst state obeys Kraus scalar rigidity $K_j = lambda_j I_(D_c)$ (`PvPCore.qcl_kraus_scalar_of_epr_restoration`), catalyst-independent halting (`PvPCore.qcl_step_halt_prob_catalyst_independent`), and Nilpotent–Krylov worst-case termination $T_"exact" <= D_s$ (`PvPCore.qcl_worst_case_runtime_le_clean_dim`, mechanizing @BFM25[Thms. 8–9]). Unitary deferred-measurement compilation maps it to a $(D_s dot q_"step")$-query `MixedOracleQAlg` (`PvPCore.compileOracleQCLToMixedAlg_acceptProb_eq`), so #thmref("Lemma", <lem:ffall>) forces $2 D_s q_"step" >= 2^n + 1$ on every slice (`PvPCore.cl_separates_from_qcl_on_oracleSlice`); paper-level diagonalization over sparse lengths $n_1 < n_2 < dots$ gives $L(O) in.not "QCL"^O$.

  For (3), for $n >= 2$, $|B_n| <= 2^(n + 1)$ satisfies $4 |B_n|^2 <= 2^(4 n)$ (`PvPCore.hadamard_frobenius_half_bound`), so $norm(P_(B_n) H^(tensor 4 n) P_(B_n))_"op" <= norm(P_(B_n) H^(tensor 4 n) P_(B_n))_F = |B_n| \/ 2^(2 n) <= 2^(1 - n) <= 1\/2$ (where $P_(B_n)$ projects onto $B_n$); applying #thmref("Theorem", <thm:clifford-qsvt>, part: "(3)") at degree $d = O(n)$ yields $2^(-Omega(n))$ EPR restoration error.
]

#theorem(title: "Symplectic Clifford obstruction versus Bennett-uncomputed QSVT-RIP")[
  + *Clifford half-support obstruction:* For every $c >= 4$ and every $c$-qubit Clifford unitary $C in "Cl"_c$, there exists an adversarially chosen stabilizer state $ket(psi_L)$ such that $B := "supp"(ket(psi_L)) union "supp"(C ket(psi_L))$ has exponentially small density $|B| \/ 2^c <= 2^(1 - floor(c\/2)) <= 1\/2$ yet $norm(P_B C P_B)_"op" = 1$ (ruling out any single fixed Clifford as a universal subset scrambler).
  + *Haar-RIP scrambling:* For small constant $delta > 0$, a Haar-random $V in U(2^c)$ satisfies $max_(|B| <= delta 2^c) norm(P_B V P_B)_"op" <= O(delta^(1\/4)) < 1$ with probability $1 - exp(-Omega(sqrt(delta) 2^c))$.
  + *Bennett-uncomputed Chebyshev QSVT @Ben89 @GSLW19:* Given $P_x^"phase" ket(tau) = (-1)^(f(x) dot bold(1)[tau in.not B_x]) ket(tau)$ and any unitary $V$ with $norm(P_(B_x) V P_(B_x))_"op" <= lambda < 1$, the 2-ancilla LCU block-encoding of $A_x := (2 I + P_x^"phase" + V^dagger P_x^"phase" V)\/4$ satisfies $A_x = I$ when $f(x) = 0$ and $0 <= A_x <= ((1 + lambda)\/2) I$ when $f(x) = 1$ (by Jordan's two-projector lemma @Jor75). Conjugating $"CNOT"_("anc" -> "out")$ by degree-$d$ normalized Chebyshev QSVT $U_"QSVT"$ for $T_d (2 t \/ (1 + lambda)) \/ T_d (2 \/ (1 + lambda))$ achieves $<= 2 sqrt(2) exp(-d sqrt(1 - lambda)) + O(d epsilon_"gate")$ $L_2$-error on every $ket(Psi)_(C R)$ (with logspace Solovay–Kitaev gate precision $epsilon_"gate" = 2^(-Omega(n))$), placing $"CL" subset.eq "EQ"_"U" "CL"_(2^(-Omega(n)))^V$.
] <thm:clifford-qsvt>

#proof[
  For (1), let $M_"sp" in "Sp"(2 c, FF_2)$ represent $C$ and let $Z_0 = {0} times FF_2^c$ be the $Z$-Lagrangian. Choosing $U_1 subset.eq Z_0$ of dimension $floor(c\/2)$ gives $dim(U_1^perp) = ceil(3 c\/2)$, so $dim(U_1^perp inter M_"sp"^(-1)(Z_0)) >= ceil(c\/2)$. Extending $U_1 + U_2$ ($U_2 subset.eq U_1^perp inter M_"sp"^(-1)(Z_0)$, $dim U_2 = ceil(c\/2)$) to a Lagrangian $L$ (`PvPCore.symplectic_lagrangian_double_intersection`) ensures $dim(L inter Z_0) >= floor(c\/2)$ and $dim(M_"sp" (L) inter Z_0) >= ceil(c\/2)$; Hilbert-space stabilizer unit retention holds directly (`PvPCore.htClifford_stabilizer_unit_retention`). Beyond Cliffords, $FF_(2^c)$ Kloosterman unitaries suffer subfield retention $norm(P_B W P_B)_"op" = 1$ at density $2^(-c\/2)$ for composite $c$ (`PvPCore.pks_c4_pure_kloosterman_subfield_trap_witness`), whereas prime $c = p$ eliminates proper subfields (`PvPCore.pks_p5_pure_kloosterman_kills_all_linear_2planes` across all $155$ linear 2-planes of $FF_2^5$), and an explicit $R$-round physical `HeavyTailQCL.bennettProbe` Coherent-OR phase-kickback cascade reduces EPR restoration error multiplicatively as $product_(r=1)^R norm(P_(B_x) W_r P_(B_x))_"op"^2$ (`PvPCore.pks_physicalBennettCascade_epr_error_bound`). Parts (2)–(3) follow at the paper level by a Sanov Beta-tail union bound over $binom(2^c, delta 2^c)$ subsets and standard even/odd Chebyshev QSVT @GSLW19.
]

= Adaptive $"BQCL"_("EPR", epsilon) subset.eq "DQC"_1$ (@BFM25[Open Problem 4]) and Catalytic Formulas <sec:bqcl-dqc1>

== Exact Reflection Decoupling versus Adaptive Cooling Blowup $kappa(A) = 2^(Omega(c_"cat"))$

For purely _unitary_ exact-catalyst subroutines $U(ket(0^s) tensor ket(tau)) = ket(psi_x) tensor ket(tau)$, projector conjugation $U(ket(0^s)bra(0^s) tensor I_(D_c)) U^dagger = ket(psi_x)bra(psi_x) tensor I_(D_c)$ decouples $cal(H)_c$ identically (`PvPCore.exact_catalyst_reflection_decoupling_complex`), so Grover reflections $I - 2 ket(0^s)bra(0^s) tensor I_(D_c)$ factor strictly onto $cal(H)_s$ without $O(k delta)$ catalyst drift (supporting paper-level $"BQL"^("BQ"_"U" "CL") subset.eq "BQ"_"U" "CL"_(2^(-"poly"(n)))$).

Adaptive measurements break unitary decoupling. If an unreachable clock branch sequentially resets $c_"cat"$ catalytic qubits to $ket(0)$ across $c_"cat"$ steps, the $(T + 1)$-step block lower-bidiagonal Liouville operator $A = I - S_"step"$ on $CC^((T + 1) D_s^2 D_c^2)$ develops condition number $kappa(A) = 2^(Omega(c_"cat"))$, defeating black-box $"BQL"$ matrix inversion @TaS13. Crucially, however, _each single step_ $cal(E)_t$ touches or resets at most $s = O(log n)$ clean qubits, so its single-step Liouville norm satisfies $norm(M_(cal(E)_t))_"op" <= sqrt(D_s) = "poly"(n)$ and hence $norm(A)_"op" <= 1 + sqrt(D_s) = "poly"(n)$.

== Choi–Frobenius $4^(c_"cat")$-Cancellation and Szegedy–Binomial Collapse to $"DQC"_1$

#lemma(title: "Universal CPTP Choi–Frobenius bound and doubled-catalyst EPR trace identity")[
  Let $Phi(rho) = sum_j K_j rho K_j^dagger$ be any CPTP channel on $cal(H)_s tensor cal(H)_c$ ($sum_j K_j^dagger K_j = I_(D_s D_c)$) with complex Liouville matrix $M_Phi = sum_j K_j tensor overline(K_j)$.
  + *Choi–Frobenius bound (`PvPBridge.complex_cptp_liouville_frob_sq_le_dim_sq`, `PvPCore.cptp_liouville_frobenius_le_dim_sq`):* The Gram matrix $J_(j, j') = "Tr"(K_j^dagger K_(j'))$ is Hermitian PSD ($J >= 0$) with $"Tr"(J) = D_s D_c$, so $norm(M_Phi)_F^2 = "Tr"(J^2) <= ("Tr" J)^2 = D_s^2 D_c^2$. For the $(T + 1)$-step CPTP clock matrix $A = I - S_"step"$, $norm(A^(-1))_F^2 <= ((T + 1)(T + 2)\/2) D_s^2 D_c^2$ and $norm(A^(-1) P_"in")_F^2 <= (T + 1) D_s^2 D_c^2$, where $P_"in"$ projects onto clock slot $t = 0$ (`PvPBridge.clockInvMat_frob_sq_le`, `PvPBridge.clockInvMat_pin_frob_sq_le`).
  + *Doubled-catalyst EPR trace identity (`PvPBridge.doubled_catalyst_liouville_trace_eq_epr_fidelity`):* For $ket(psi_"out"^((s))) = D_s^(-1\/2) sum_(x in {0, 1}^s) (-1)^(x_1) ket(x comma x)$ and $O_"acc"^((s)) = Z_1 tensor I_(s - 1)$,
    $ (sqrt(D_s)) / (D_c^2) "Tr"_(D_c^2) bra(psi_"out"^((s))) M_Phi ket(0^s comma 0^s) = "Tr"((O_"acc"^((s)) tensor ket(Phi^+)bra(Phi^+)_(C R)) (Phi tensor "Id"_R)(ket(0^s)bra(0^s) tensor ket(Phi^+)bra(Phi^+)_(C R))). $
] <lem:choi-frob>

#theorem(title: [Adaptive collapse $"QCL" subset.eq "BQCL" subset.eq "BQCL"_("EPR", epsilon) subset.eq "DQC"_1$ (@BFM25[Open Problem 4])])[
  For every constant $0 <= epsilon < 1\/12$, $"BQCL"_("EPR", epsilon) subset.eq "DQC"_1$. Specifically:
  + *Mechanized spectral-walk core (`PvPBridge.bqcl_epr_eps_in_dqcLog_composed_bias_gap`):* Given any $T$-step CPTP clock matrix $A$ on $(T + 1) D_s^2 D_c^2$ states and any unitary block-encoding $U_A$ of $tilde(A) := A \/ alpha_A$ ($alpha_A >= 1$), there exist explicit $D_c$-independent polynomial parameters $delta_0^(-1) <= 24 (T + 2)^2 D_s^3$ and $K = 2^m <= 2 (24 alpha_A^2 D_s (24 (T + 2)^2 D_s^3)^3 + 1)$ such that the Binomial–Chebyshev Szegedy walk trace quantity $p_0 in [0, 1]$ satisfies
    $ p_"acc" >= 2\/3 ==> p_0 >= 1 / 2 + alpha_A / (12 K sqrt(D_s)), quad p_"acc" <= 1\/3 ==> p_0 <= 1 / 2 - alpha_A / (12 K sqrt(D_s)). $
  + *Logspace-uniform $"DQC"_1$ circuit reduction:* Stinespring-dilating each $O(log n)$-clean-qubit CPTP step on $O(s)$ ancilla wires yields an explicit logspace-uniform $"poly"(n)$-gate unitary block-encoding $U_A$ with $alpha_A <= 1 + sqrt(D_s) = "poly"(n)$, realizing bias $plus.minus 1\/"poly"(n)$ in $"DQC"_(O(log n))$ and hence in $"DQC"_1$ via $"DQC"_(O(log n)) = "DQC"_1$ @SJ08 (@BFM25[Lemma 52]).
] <thm:bqcl-dqc1>

#proof[
  Let $U_"shift" := ket(T comma psi_"out"^((s)))bra(0 comma 0^s comma 0^s) tensor I_(D_c^2)$ be the rank-$D_c^2$ clock-endpoint partial isometry ($norm(U_"shift")_1 = D_c^2$). By #thmref("Lemma", <lem:choi-frob>, part: "(2)") and Schatten-$1$ duality (`PvPBridge.epr_catalytic_trace_norm_to_bias_error`), $mu := (sqrt(D_s)\/D_c^2) "Tr"(A^(-1) U_"shift"^dagger)$ lies within $plus.minus epsilon$ of $2 p_"acc" - 1$ ($>= 1\/3 - epsilon$ on YES, $<= -1\/3 + epsilon$ on NO). Define the Szegedy reflection walk @Sze04 $W_"walk" := -R_0 (U_A R_0 U_A^dagger)$, where $R_0 = 2 Pi_0 - I$ reflects around the zero block-encoding ancilla (`PvPBridge.complex_szegedy_walk_block_encoding_chebyshev`). By Euler's Binomial–Chebyshev coin identity
  $ ((1 + cos theta) / 2)^k = 4^(-k) sum_(b in {0, 1}^(2 k)) T_(|"wt"(b) - k|)(cos theta) $
  (`PvPBridge.binomial_chebyshev_coin_expansion`), averaging $(k, b) in [0, K) times {0, 1}^(2 K)$ using the prefix weight $"wt"(b_(< 2 k))$ yields $(1 + (alpha_A \/ (K sqrt(D_s))) "Re" mu_K)\/2$, where $mu_K := (sqrt(D_s)\/D_c^2) "Tr"(P_K (A^dagger) U_"shift"^dagger)$ and $P_K (A^dagger) := alpha_A^(-2) A^dagger sum_(k=0)^(K-1) (I - alpha_A^(-2) A A^dagger)^k$ (`PvPBridge.uniform_coin_szegedy_walk_eq_truncated_neumann`; note `PvPBridge.halmos_unitary_block_encoding_exists` separately certifies unconditional matrix-level block-encoding existence).

  Taking the complex SVD $A = U_"svd" "diag"(s_i) V_"svd"^dagger$ (`PvPBridge.exists_complex_svd_of_invertible`, left/right columns $u_i, v_i$), $P_K (A^dagger) - A^(-1) = -V_"svd" "diag"(s_i^(-1)(1 - (s_i \/ alpha_A)^2)^K) U_"svd"^dagger$. Since $sum_i |v_i^dagger U_"shift"^dagger u_i| <= norm(U_"shift")_1 = D_c^2$:
  - *Large modes ($s_i > delta_0$):* $|E_"large"| <= (sqrt(D_s) \/ delta_0)(1 - (delta_0 \/ alpha_A)^2)^K <= 1\/24$ (`PvPBridge.dqcWalkK_large_mode_error_le`).
  - *Small modes ($s_i <= delta_0$):* Because $U_"shift"^dagger$ factors through $P_"in"$, Cauchy–Schwarz with $1 <= delta_0 \/ s_i$ gives $sum_(s_i <= delta_0) s_i^(-1) |v_i^dagger U_"shift"^dagger u_i| <= delta_0 norm(A^(-1))_F norm(A^(-1) P_"in")_F$. By #thmref("Lemma", <lem:choi-frob>, part: "(1)"), *$D_c^2 = 4^(c_"cat")$ cancels identically* against $1\/D_c^2$, yielding $|E_"small"| <= delta_0 (T + 1) sqrt((T + 2)\/2) D_s^(5\/2) = 1\/24$ (`PvPBridge.truncated_neumann_svd_4c_error_bound`).
  Thus $|mu_K - mu| <= 1\/12$, proving (1) for all $epsilon < 1\/12$. For (2), each CPTP step on $s = O(log n)$ clean qubits Stinespring-dilates to a unitary $V$ whose 1-ancilla LCU `(H ⊗ I) ctrl(-V) (H ⊗ I)` block-encodes $(I - S)\/2$ exactly (`PvPCore.abqcl_stinespring_lcu_block_encoding_unitary_and_exact`), giving an explicit logspace-uniform LCU block-encoding $U_A$ on $O(log T + s) = O(log n)$ clean ancillas. Preparing the clean registers uses $k = O(log n)$ clean qubits ($"DQC"_k$); averaging over $2^k$ Pauli-$Z$ masks expresses any $"DQC"_k$ trace identically as an average of one-clean-qubit Hadamard tests (`PvPCore.abqcl_dqck_eq_average_dqc1_hadamard_tests`, bridged to complex Mathlib matrices in `PvPBridge.shor_jordan_dqck_trace_eq_avg_dqc1_complex`), extracting a single $"DQC"_1$ Hadamard test that preserves any $"DQC"_k$ trace gap $Delta$ (`PvPCore.abqcl_dqck_gap_implies_dqc1_hadamard_test_separation`, @SJ08).
]

== Shallow Quantum Separations and Constant-Register Catalytic Formulas

#proposition(title: [Dual-subspace oracle separation and constant-register catalytic formula trichotomy])[
  + *Shallow quantum circuits escape $"BQCL"$ (`PvPCore.abqcl_dual_subspace_qnc0_separates_from_dqck_and_walk_reduced_bqcl`):* On the indexed Dual-Subspace coset oracle $O_M$ over $FF_2^m times FF_2^m$, an explicit 1-query gate-level $"QNC"^(0, O)$ circuit accepts YES with probability $1 - 2^(-m)$ and NO with probability $0$ (`PvPCore.abqcl_dual_subspace_qnc0_circuit_exact`), whereas every $T$-query $"DQC"_k^O$ circuit of arbitrary catalyst dimension $d$ satisfies $2^m (Delta p)^2 <= 16 dot 2^k T^2$ (`PvPCore.abqcl_dual_subspace_dqck_T_query_lower_bound`), refuting $"DQC"_1^O$ and walk-reduced $"BQCL"_("EPR", epsilon)^O$ up to $2^(Omega(m))$ queries.
  + *Determinant-center root-of-unity lock (`PvPCore.center_commutator_root_of_unity`):* Over any commutative ring $cal(R)$, if $A, B, V in "GL"(d, cal(R))$ satisfy $[A, V B V^(-1)] = lambda I_d$, taking determinants forces $lambda^d = 1$. On $"SU"(2)$, $"Tr"([R_x (theta_1), R_z (theta_2)]) = 2 - 4 sin^2 (theta_1\/2) sin^2 (theta_2\/2)$ equals $plus.minus 2$ (a scalar matrix $plus.minus I_2$) iff $sin(theta_1\/2) sin(theta_2\/2) in {0, plus.minus 1}$ (`PvPCore.su2_rx_rz_exact_restoration_locus`).
  + *Two-qudit $FF_4$ Quantum Catalytic Ben-Or–Cleve (`PvPCore.quantum_ben_or_cleve_f4_mul`, `PvPCore.evalArithF4_restores_catalyst`):* Writing $X_4 (a) ket(y) = ket(y + a)$ over $FF_4$ and $W_4 := ("DFT"_4 tensor I_4)(ket(0)bra(0) tensor I_4 + sum_(u in FF_4^times) ket(u)bra(u) tensor M_u^T "DFT"_4)("DFT"_4 tensor I_4) in O(16, ZZ[1\/2])$ (where $M_u ket(y) = ket(u y)$), the group commutator satisfies $[I_4 tensor X_4 (a), W_4 (I_4 tensor X_4 (b)) W_4^T] = X_4 (a b) tensor I_4$ with exact $+1$ phase, evaluating arbitrary $FF_4$-arithmetic formulas on $2$ qudits ($16$ states, beating classical $3$-register Ben-Or–Cleve @BOC92 at $64$ states; the construction extends at the paper level to any $FF_q$ at $q^2 < q^3$ states).
  + *Single-wire Clifford+$T$ $"NC"^1$ commutator trees (`PvPCore.zero_clean_qubit_nc1_phase_oracle`):* Using $H [X^(x_1), T X^(x_2) T^dagger] H = i^(x_1 and x_2) X^(x_1 and x_2)$ and $[gamma_1 A, gamma_2 B] = [A, B]$ ($|gamma_j| = 1$), every depth-$d$ De Morgan formula compiles in $<= 2 dot 4^d$ queries to a 1-qubit Clifford+$T$ unitary $U_"tree" (x) = gamma(x) X^(f(x))$ satisfying $[U_"tree" (x), Z] = (-1)^(f(x)) I_2$ (`0` workspace qubits beyond the single target wire; adding $1$ clean control qubit reads out $(-1)^(f(x))$ observables cleanly, providing a catalytic Clifford+$T$ counterpart to Barrington @Bar89, Ablayev–Moore–Pollett @AMP02, and the poly-catalyst low-depth regime of @FMSS26).
] <prop:formulas>

= Permuted ROBP Width Thresholds and White-Box Extremal Forrelation <sec:robp>

== Settling the Permuted ROBP 2-Forrelation Width Hierarchy: $w^*_"count" = 3 < w^*_"bent" = 4$

For $f, g : {0, 1}^N -> {0, 1}$ ($F = (-1)^f, G = (-1)^g$), the 2-Forrelation is $Phi(f, g) := 2^(-3 N\/2) S(f, g)$ where $S(f, g) := sum_(x, y in {0, 1}^N) (-1)^(f(x) + x dot y + g(y))$. When $f$ and $g$ are ROBPs in the _same_ variable order, $S(f, g)$ is a signed path sum of a width-$(w_f w_g)$ layered graph, placing exact evaluation in $"GapL"$ (and in $"L"$ for constant width); similarly, for shallow 2-Forrelation circuits whose measured wire has backward lightcone $L$ of constant size $|L| = O(1)$, marginal acceptance probabilities quantize into $2^(-3 |L|) ZZ$ (`PvPCore.forr_lightcone_marginal_quantization_gap`, extending @FGHZ05). Introducing a known wire permutation $g compose pi$ ($pi in S_N$) separates the exact counting threshold $w^*_"count" = 3$ from the bent/quantum witness threshold $w^*_"bent" = 4$:

#theorem(title: [Permuted ROBP 2-Forrelation width transitions ($w^*_"count" = 3 < w^*_"bent" = 4$)])[
  + *Width $2$ exact CP-rank collapse:* Every width-$2$ ROBP $f$ on $N$ bits admits an explicit CP-rank $<= N + 1$ decomposition of $(-1)^f$ into factorized products (`PvPCore.width2_robp_cp_rank_le_succ`), yielding $norm(hat(F))_1 <= N + 1$ (refining the $O(N)$ Fourier-$L_1$ bound of @BDVY13[Lem. 2.2] to an explicit rank-$<= (N + 1)$ sum), $|Phi(f, g compose pi)| <= (N + 1) 2^(-N\/2)$, and exact $O(N^2 w_g)$ integer evaluation in $"GapL"$ ($"L"$ at constant $w_g$).
  + *Width $(3, 3)$ exact $"GapP"$-completeness:* For any $V$-variable CNF $Psi$ of $m$ clauses ($N = sum_(j=1)^m k_j$ literal occurrences), pairing the width-$3$ read-once clause ROBP $f_Psi$ with the width-$3$ ROBP $g_"even"$ testing even parity on each variable's occurrence block ($V_"copy"^perp$) under grouping permutation $pi$ gives (`PvPCore.w3ef_width3_cnf_dualCopy_exact_identity`)
    $ S(f_Psi, g_"even" compose pi) = 2^(N - V + 2) dot sharp "SAT"(Psi) - 2^N (1 + 2 Psi(0^V)), $
    making exact evaluation $"GapP"$-complete (and testing $Phi > 0$ $"PP"$-complete), even when $f, g$ are fixed universal width-$3$ functions and only $pi in S_N$ varies (`PvPCore.w3ef_pure_perm_vertexCover_identity`).
  + *Width $3$ coupled $11\/4$ and $15\/4$ $L_1$-contractions and unconditional bent impossibility:* On the zero-sum hyperplane $W_0 = {u in ZZ^3 : u_0 + u_1 + u_2 = 0}$, any three width-$3$ ROBP layers with unhalved branch operators $L_t (y_t) := A_0^((t)) + (-1)^(y_t) A_1^((t))$ satisfy (`PvPCore.w3ef_width3_three_step_l1_le_11_div_4`)
    $ 1 / 8 sum_(y in {0, 1}^3) norm(u^T L_1 (y_1) L_2 (y_2) L_3 (y_3))_1 <= 11 / 4 norm(u)_1 quad (forall u in W_0), $
    where $11\/4 = 2.75 < 2 sqrt(2) approx 2.8284$. Across four layers, the coupled average satisfies the strictly sharper rational contraction $1\/16 sum_(y in {0, 1}^4) norm(u^T L_1 (y_1) L_2 (y_2) L_3 (y_3) L_4 (y_4))_1 <= (15\/4) norm(u)_1$ ($15\/4 = 3.75 < 4$, tightening the normalized per-bit decay from $(121\/128)^(1\/6) approx 0.9907$ to $(15\/16)^(1\/4) approx 0.9840$, mechanized in `Width3ExtremalForrelation.lean` and cross-checked exhaustively across all $729^4$ four-tuples in `extremal_forr_crypt.rs`). Consequently, for _every_ width-$3$ ROBP $f$ on $N = 3 Q + R$ bits ($R in {0, 1, 2}$) and _every_ Boolean function $g$, $49 dot 128^Q dot 2^R dot S(f, g)^2 <= 1296 dot 121^Q dot 2^(3 N)$ (`PvPCore.w3ef_width3_forrelation_sixth_pow_decay`), so $|Phi(f, g)| <= (36\/7)(121\/128)^(Q\/2) 2^(-R\/2)$ (strictly decaying below $1$ for $N >= 180$), and a separate last-layer Parseval pigeonhole proof rules out width-$3$ bent ROBPs _for every $N >= 3$_ (`PvPCore.w3ef_no_width3_bent_for_N_ge_3`, tight to $N = 2$).
  + *Width $4$ bentness, `Scaled-PromiseBQP`-hardness, and the $k$-Forrelation crossing cliff:* Width $4$ is the smallest width admitting permuted bent witnesses with $|Phi(f, g compose pi)| = 1$ (`PvPCore.forrelation_with_permuted_bent`) and encoding $v$-variable degree-$3$ hypergraph phase polynomials via width-$4$ `RingCopy` gadgets at gap $|Phi| >= 2^(K - N\/2)\/3$ (`PvPCore.cubicHypergraph_to_width4_ringCopy_2forr`). At constant additive error $plus.minus 1\/"poly"(N)$, exact $O(N w^2)$ quadratic-form prefix-marginal Fourier sampling @VdN11 @SVdN13 (`PvPCore.robpk_sequential_sampler_chain_rule`, `PvPCore.robpk_2forr_chebyshev_sample_bound`, `PvPCore.robpk_3forr_chebyshev_sample_bound`, `PvPCore.crk4_three_perm_4forr_chebyshev_bound`) places poly-width permuted $k in {2, 3}$ and _3-permutation_ $k = 4$ Forrelation in $"PromiseBPP"$, whereas _4-permutation_ $k = 4$ at width $4$ embeds scale-$1$ bipartite cubic $"IQP"$ (`PvPCore.crk4_bipartite_iqp_eq_width4_4forr`, `#P`-hard @BJS11) and poly-$k$ width-$>= 2$ reaches constant-gap $"PromiseBQP"$-completeness (`PvPCore.robpk_poly_kforr_width2_universal`). Whether width-$4$ permuted 2-Forrelation derandomizes from $"PromiseBPP"$ to $"PromiseP"$ remains open.
] <thm:robp>

#proof[
  (1) Unrolling the 2-state sign difference $Z_i (x) = c_i (x_i) + m_i (x_i) Z_(i - 1) (x)$ ($c_i, m_i in {-1, 0, +1}$) decomposes $(-1)^f$ into $<= N + 1$ rank-$1$ products. (2) Expanding $bold(1)[y in V_"copy"^perp]$ in Walsh characters restricts $x$ to constant-per-variable assignments $z in {0, 1}^V$, summing $(-1)^(Psi(z))$. (3) Every $u in W_0$ is a non-negative integer combination of the six basis differences $plus.minus (1, -1, 0), plus.minus (1, 0, -1), plus.minus (0, 1, -1)$ with $norm(u)_1 = 2 sum c_j$ (`PvPCore.w3ef_hexagon_decomp`), reducing the bound to $u_A = (1, -1, 0)$ (target unhalved sum $8 times (11\/4) norm(u_A)_1 = 44$). Quotienting the $27$ maps $[3] -> [3]$ into $5$ $S_3$-orbits classifies 1-step outputs into $4$ canonical vectors (factor $<= 3\/2$), 2-step outputs into $12$ canonical vectors (factor $<= 2$), and certifies all $486$ step-$3$ orbit transitions at $<= 44$. For $N >= 3$, the final width-$3$ layer realizes at most $3$ of the $4$ single-bit functions on $x_N$, making one of $h_(plus.minus) (x') := F(x', 0) plus.minus F(x', 1) in {-2, 0, +2}$ sign-definite ($h^2 = plus.minus 2 h$); if $f$ is bent, Parseval forces $2^(2 N) <= 4 dot 2^N ==> N <= 2$. (4) `RingCopy` checks equality across $4$-wire variable rings via permuted width-$4$ dual blocks, equating $S$ to $2^N$ times the degree-$3$ phase sum of an arbitrary quantum circuit's Hadamard-echo reduction.
]

== White-Box Extremal Forrelation Cryptanalysis (@GS26 and @CCM26)

In `WB-ExtForr` @GS26 @CCM26, given descriptions of bent $f : FF_2^n -> FF_2$ ($n = 2 m$) and $g(y) = tilde(f)(y) xor sigma$ ($hat(F)(y) = 2^(-m)(-1)^(tilde(f)(y))$), one must find $sigma in {0, 1}$.

#proposition(title: "Single-point ROBP collapse and algebraic structure of GS26 / CCM26 ANF attacks")[
  + *Mechanized single-point ROBP collapse (`PvPCore.w3ef_extremal_single_point_sign`):* $(-1)^sigma = (-1)^(g(0^n)) dot 2^(-m) sum_x (-1)^(f(x)) = (-1)^(f(0^n)) dot 2^(-m) sum_y (-1)^(g(y))$. Thus `WB-ExtForr` lies in deterministic $"P"$ (using $1$ evaluation $g(0^n)$ when $f$ is summed, or $f(0^n)$ when $g$ is summed) whenever _either_ $f$ or $g$ is a poly-width ROBP in _any_ variable order.
  + *Mechanized derivative-chain and char-$2$ slice lemmas:* (i) On $V_r := {u in FF_2^n : deg(D_u f) <= r - 1}$, the top-degree discrete derivative $u |-> (D_u f)_("deg" = r - 1)$ is $FF_2$-linear, so $FF_2^n = V_d supset.eq dots.c supset.eq V_2$ is a nested chain of linear subspaces computable by Gaussian elimination (`PvPCore.w3ef_top_degree_derivative_linear`, `PvPCore.w3ef_linear_chain_subspace`); (ii) for any Maiorana–McFarland bent function on $FF_2^m times FF_2^m$ vanishing/affine on a known $m$-dimensional subspace $W$, $sigma$ is recovered from $1$ evaluation of $g$ (`PvPCore.w3ef_mm_subspace_single_query_break`); and (iii) for any symmetric zero-diagonal cubic form over $FF_2$, pairing $i < j$ against $j < i$ forces every second-derivative bilinear slice $B(r_2)$ to satisfy $B(r_2) r_2 = 0$ (`PvPCore.w3ef_char2_cubic_slice_singular`), and since $B(r_2)$ is alternating on even dimension $n = 2 m$ (hence of even rank), every slice has corank $>= 2$.
  + *White-box ANF cryptanalysis up to symbolic degree-$4$ Kasami ($n = 22$) versus the opaque $"P/poly"$ boundary:* Building on (2), `LinearChain-DicksonArf` solves constant-degree-$d$ expanded-ANF @GS26 instances in $O(n^(d + 1))$ time (`34/34` in `extremal_forr_crypt.rs`), and `Corank2-KernelRankHarvest` breaks cubic Gold-APN $cal(M)^sharp$ @CCM26 instances in $O(n^4)$ time (`16/16`). Extending past $cal(M)^sharp$, $"GL"(n, FF_2)$-covariant extended-derivation Lie algebras $frak("der")_"ext" (F_d)$ (`PvPCore.sek_gl_extDerivAlgebra_covariance`) break affine-scrambled + affine-modulated Dillon $cal(P S)_("ap")$ spreads (`psap_kloosterman_frontier.rs`), and Frobenius-truncated char-$2$ jets $J_2 (n) = FF_2 [z] \/ (z_1^2, dots, z_n^2)$ with quadratic derivative-span `[2]`-Lie stabilizer $frak("stab")(cal(Q)_F)$ and $FF_4$-even trace-bilinear projection (`PvPCore.kfj_quadDerivSpan_stabLie_gl_conjugate`, `PvPCore.kfj_observable_f4_single_query_break`) break symbolic degree-$4$ Kasami ($k = 3, d = 57$) ANFs in $O(n^5)$ time up to non-weakly-normal $n = 22$ ($|F| = 4,544$, `83 ms` in `kasami_jet_crypt.rs` @CDDL06) as well as Dobbertin Niho. Because expanded ANFs have polynomial input size $|F| = O(n^d)$ _iff_ $d = O(1)$—whereas degree-$n\/2$ bent families have dense ANF size $S = Theta(binom(n, n\/2)) = tilde(Theta)(2^n)$, where Fast Möbius + FWHT runs in $tilde(O)(S)$—nontrivial $"poly"(n)$-size white-box hardness requires _opaque Boolean circuits_ $C_F in "P/poly"$ (exemplified by degree-$m$ Payne hyperovals @Payne85, where both $frak("der")_"ext" = "span"{I}$ and $frak("stab")(cal(Q)_F) = frak("gl")(n)$ collapse on $F_m$ while $J_2^((6))$ Fitting dimensions remain distinguishable).
] <prop:extforr>

= Mechanized Verification Scope (`lean/PvPCore` and `lean-bridge/PvPBridge`)

We separate what is kernel-verified in Lean 4.36.0 versus proved at the paper level or validated empirically in Rust:
- *Kernel-checked in Lean 4 (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms):* Every declaration listed in Table 1—all `PvPCore` modules are `100%` `Classical.choice`-free (relying at most on `[propext, Quot.sound]`), while `PvPBridge` uses standard Lean axioms over Mathlib `CC`/`RR`. Specifically, Lean mechanizes: the `ConcreteDetCatMachine -> LMTGraph` compiler with subtree-height Euler first-hitting-time bound (`concrete_det_cat_machine_kac_and_lmt_graph`) and the `{pauliX, cnot, toffoli}` `PvPCore.CircuitCode` gate compiler for `LMT00`/stall/Bennett-probe/shift-counter (`HeavyTailCircuitCompiler.lean`); the end-to-end symbolic mixed-oracle circuit-to-3-peel-polynomial compiler, stepwise `BFM+25` §4 halting/Kraus-rigidity separation, and the `D_s = 16` same-clean-dimension stepwise $"CL"^O$ vs. $"QCL"^O$ separation (`stepwise_cl_vs_qcl_same_clean_dim_separation` in `QuantumCatalyticOracleClosing.lean`); the Clifford symplectic/stabilizer barrier (`HeavyTailQCL.lean`) and composite-$c$ subfield scar vs. prime-$p$ ($p = 5$) Kloosterman scrambling and physical Bennett Coherent-OR cascade (`PrimeKloostermanScrambling.lean`); the 1-ancilla Stinespring LCU block-encoding (`abqcl_stinespring_lcu_block_encoding_unitary_and_exact`), the average `DQC_1` Hadamard-test Pauli-$Z$ mask reductions (`abqcl_dqck_eq_average_dqc1_hadamard_tests`, `abqcl_dqck_gap_implies_dqc1_hadamard_test_separation`), the Dual-Subspace $"QNC"^(0, O)$ separation, the $FF_4$ Ben-Or–Cleve and Clifford+$T$ $"NC"^1$ commutator trees (`AdaptiveBQCLCollapse.lean`), and the 4-stage complex SVD + Binomial–Chebyshev Szegedy walk bias-gap theorem plus complex Shor–Jordan trace weld (`AdaptiveBQCLBridge.lean`); and the width-2 CP-rank, width-3 `#SAT`/`#Vertex-Cover`, 3-step $11\/4$ and 4-step $15\/4$ width-3 coupled $L_1$-contraction theorems, $N >= 3$ bent impossibility, width-4 `RingCopy` scaled reduction, $k$-Forrelation prefix-marginal Chebyshev variance bounds and 4-permutation $k = 4$ cubic `"IQP"` embedding (`Width3ExtremalForrelation.lean`, `PermutedROBPForrelation.lean`, `ROBPForrelationBPPCollapse.lean`, `CrossedROBPk4Cliff.lean`, `WhiteBoxForrelation.lean`, bridged to Mathlib `QQ` via `FrontierAssuranceBridge.lean`), and white-box derivative/slice, extended-derivation covariance, and $J_2 (n)$ Frobenius-jet $FF_4$-even projection lemmas (`ScrambledExtremalAndKloosterman.lean`, `KasamiFrobeniusJets.lean`). Across the Lean/Rust boundary, `GoldenVectorAssurance.lean` and `test_lean_golden_vectors.rs` certify bit-exact parity across seven algebraic and simulation subsystems.
- *Paper-level and Rust-validated steps:* Uniform multi-tape logspace Turing-machine (`SPACE[O(log n)]`) gate-string emission; the logspace Nisan–Wigderson / Klivans–van Melkebeek @NW94 @IW97 @KvM02 hitting-set generator construction instantiating the `QuarterHSG` hypothesis of `compiled_hsg_derandomizes_cl_to_equ_cl` in #thmref("Theorem", <thm:cl-collapse>, part: "(3)"); RAM and probabilistic Turing-machine time-complexity models wrapping our exact `ROBPForrelationBPPCollapse.lean` and `CrossedROBPk4Cliff.lean` sequential prefix-marginal chain-rule and Chebyshev variance theorems (transported to Mathlib `QQ` via `PvPBridge.exactRatToRatRingHom`) into `"PromiseBPP"` complexity-class inclusions; sparse diagonalization across input lengths in #thmref("Theorem", <thm:oracle-sep>, part: "(2)"); the Haar Beta-net tail and Chebyshev QSVT @GSLW19 in #thmref("Theorem", <thm:clifford-qsvt>, part: "(2)–(3)"); CPTP-machine-to-walk compilation instantiating `AbqclWalkReducedBQCL`; and secret-$"GL"(2 m, FF_2)$ algorithmic runtime bounds on @GS26, @CCM26, Dillon $cal(P S)_("ap")$, and symbolic degree-$4$ Kasami ($n = 22$) ANFs (validated empirically in `extremal_forr_crypt.rs`, `psap_kloosterman_frontier.rs`, `kasami_jet_crypt.rs`, and `test_lean_golden_vectors.rs`).

#figure({
  set text(size: 7.7pt)
  set par(justify: false)
  table(
    columns: (1.28fr, 2.38fr, 1.19fr),
    inset: 4.1pt,
    align: (left, left, left),
    [*Result in this paper*], [*Verified Lean 4 declarations (`Layer:name`)*], [*Module & axiom profile*],
    [Lemma 1: Half-edge `LMT00` bijection, `ConcreteDetCatMachine -> LMTGraph` compiler, & Euler–Kac $2 S C$ tail], [`Core:lmt00_phi_bijective`\ `Core:lmt00_euler_kac_sum_le`\ `Core:lmt00_markov_slow_le`\ `Core:lmt00_reversible_exact_hit_time`\ `Core:concrete_det_cat_machine_kac_and_lmt_graph`], [`HeavyTailQCL.lean` & `HeavyTailCircuitCompiler.lean` (`Choice`-free)],
    [Theorem 2: Stall $S_x$, Bennett probe, Adelman shifts, `QuarterHSG` hook, & `{X, CNOT, Toffoli}` compiler], [`Core:stallStep_bijective`\ `Core:truncated_bennett_probe_exact_epr`\ `Core:exists_shift_cover_constructive`\ `Core:compiled_rclp_evalCircuitMat_exact`\ `Core:compiled_lmt00_cl_poly_realizesCatalytic`\ `Core:compiled_hsg_derandomizes_cl_to_equ_cl`\ `Bridge:complex_hilbert_rclp_in_equ_cl`], [`HeavyTailQCL.lean` & `HeavyTailCircuitCompiler.lean` (`Choice`-free) + `PvPBridge/HeavyTailQCLBridge.lean`],
    [Lemma 3 & Theorem 4: Mixed-oracle 3-peel bound & `D_s = 16` same-clean-dim $"CL"^O$ vs. $"QCL"^O$], [`Core:mixedAlgDiffSymPoly_spec`\ `Core:cleanMonomial_matching_count_eq`\ `Core:no_T_query_mixed_eqp_alg_solves_oracleSlice`\ `Core:qcl_kraus_scalar_of_epr_restoration`\ `Core:qcl_worst_case_runtime_le_clean_dim`\ `Core:compileOracleQCLToMixedAlg_acceptProb_eq`\ `Core:cl_separates_from_qcl_on_oracleSlice`\ `Core:stepwise_cl_vs_qcl_same_clean_dim_separation`], [`QuantumCatalyticOracleClosing.lean` (`Choice`-free)],
    [Theorem 5(1): Clifford half-support barrier & prime-$p$ Kloosterman Bennett cascades], [`Core:symplectic_lagrangian_double_intersection`\ `Core:htClifford_stabilizer_unit_retention`\ `Core:hadamard_frobenius_half_bound`\ `Core:pks_c4_pure_kloosterman_subfield_trap_witness`\ `Core:pks_p5_pure_kloosterman_kills_all_linear_2planes`\ `Core:pks_physicalBennettCascade_epr_error_bound`], [`HeavyTailQCL.lean` & `PrimeKloostermanScrambling.lean` (`Choice`-free)],
    [Lemma 6 & Theorem 7: Complex Choi–Frobenius $4^c$-cancellation, Szegedy–Binomial walk gap, Stinespring LCU, & average $"DQC"_1$ reduction], [`Core:cptp_liouville_frobenius_le_dim_sq`\ `Core:szegedy_walk_block_encoding_chebyshev`\ `Core:abqcl_stinespring_lcu_block_encoding_unitary_and_exact`\ `Core:abqcl_dqck_eq_average_dqc1_hadamard_tests`\ `Core:abqcl_dqck_gap_implies_dqc1_hadamard_test_separation`\ `Bridge:complex_cptp_liouville_frob_sq_le_dim_sq`\ `Bridge:doubled_catalyst_liouville_trace_eq_epr_fidelity`\ `Bridge:binomial_chebyshev_coin_expansion`\ `Bridge:truncated_neumann_svd_4c_error_bound`\ `Bridge:bqcl_epr_eps_in_dqcLog_composed_bias_gap`\ `Bridge:shor_jordan_dqck_trace_eq_avg_dqc1_complex`], [`AdaptiveBQCLCollapse.lean` (`Choice`-free) + `PvPBridge/AdaptiveBQCLBridge.lean` (std axioms)],
    [Proposition 8(1)–(4): Dual-Subspace $"QNC"^(0,O)$ separation, determinant-center lock, $FF_4$ Ben-Or–Cleve, & Clifford+$T$ $"NC"^1$ trees], [`Core:abqcl_dual_subspace_qnc0_separates_from_dqck_and_walk_reduced_bqcl`\ `Core:center_commutator_root_of_unity`\ `Core:su2_rx_rz_exact_restoration_locus`\ `Core:quantum_ben_or_cleve_f4_mul`\ `Core:evalArithF4_restores_catalyst`\ `Core:zero_clean_qubit_nc1_phase_oracle`], [`AdaptiveBQCLCollapse.lean` (`Choice`-free)],
    [Theorem 9: ROBP width transitions ($w = 2, 3, 4$), 3-step $11\/4$ & 4-step $15\/4$ contractions, $N >= 3$ bent no-go, & $k$-Forrelation crossing cliff], [`Core:width2_robp_cp_rank_le_succ`\ `Core:w3ef_width3_cnf_dualCopy_exact_identity`\ `Core:w3ef_pure_perm_vertexCover_identity`\ `Core:w3ef_width3_three_step_l1_le_11_div_4`\ `Core:w3ef_width3_forrelation_sixth_pow_decay`\ `Core:w3ef_no_width3_bent_for_N_ge_3`\ `Core:cubicHypergraph_to_width4_ringCopy_2forr`\ `Core:forr_lightcone_marginal_quantization_gap`\ `Core:robpk_sequential_sampler_chain_rule`\ `Core:crk4_three_perm_4forr_chebyshev_bound`\ `Core:crk4_bipartite_iqp_eq_width4_4forr`\ `Bridge:exactRatToRatRingHom`], [`Width3ExtremalForrelation.lean`, `PermutedROBPForrelation.lean`, `ROBPForrelationBPPCollapse.lean`, `CrossedROBPk4Cliff.lean`, `WhiteBoxForrelation.lean` (`Choice`-free) + `PvPBridge/FrontierAssuranceBridge.lean`],
    [Proposition 10(1)–(3): Single-point `WB-ExtForr`, derivative chain, cubic slice, $frak("der")_"ext"$, & $J_2 (n)$ Kasami $FF_4$-even break], [`Core:w3ef_extremal_single_point_sign`\ `Core:w3ef_top_degree_derivative_linear`\ `Core:w3ef_linear_chain_subspace`\ `Core:w3ef_char2_cubic_slice_singular`\ `Core:w3ef_mm_subspace_single_query_break`\ `Core:sek_gl_extDerivAlgebra_covariance`\ `Core:kfj_quadDerivSpan_stabLie_gl_conjugate`\ `Core:kfj_observable_f4_single_query_break`], [`Width3ExtremalForrelation.lean`, `ScrambledExtremalAndKloosterman.lean`, & `KasamiFrobeniusJets.lean` (`Choice`-free) + Rust suites],
  )
},
  caption: [Correspondence between mathematical results in this paper and verified Lean 4 declarations.],
)

#bibliography("refs.bib", title: "References", style: "association-for-computing-machinery")
