#set document(
  title: "Clean-Purity Monogamy and the Relativized Failure of Quantum Catalytic Space Collapse",
  author: "Ember Arlynx",
)

#set page(
  paper: "us-letter",
  margin: (x: 1.0in, y: 1.0in),
  numbering: "1",
)

#set text(
  font: "New Computer Modern",
  size: 10.5pt,
)

#set par(
  justify: true,
  leading: 0.62em,
)

#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)")

#let tensor = $⊗$
#let thmcounter = counter("thm")

#let thmbox(kind, title, body) = block(
  width: 100%,
  inset: (x: 10pt, y: 8pt),
  stroke: (left: 2pt + luma(70)),
  fill: luma(248),
  above: 0.9em,
  below: 0.9em,
)[
  #thmcounter.step()
  *#kind #context thmcounter.display()#if title != none [ (#title)].* #emph(body)
]

#let theorem(title: none, body) = thmbox("Theorem", title, body)
#let proposition(title: none, body) = thmbox("Proposition", title, body)
#let corollary(title: none, body) = thmbox("Corollary", title, body)
#let definition(title: none, body) = thmbox("Definition", title, body)
#let remark(title: none, body) = block(
  width: 100%,
  above: 0.7em,
  below: 0.7em,
)[
  *Remark#if title != none [ (#title)].* #body
]
#let proof(body) = block(
  width: 100%,
  above: 0.5em,
  below: 0.9em,
)[
  _Proof._ #body #h(1fr) $square$
]

#align(center)[
  #text(size: 16.5pt, weight: "bold")[
    Clean-Purity Monogamy and the Relativized Failure of Quantum Catalytic Space Collapse
  ]
  #v(0.6em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.2em)
  #text(size: 9.5pt, fill: luma(90))[December 2026 — Mechanized Companion Artifact: `lean/PvPCore` (Lean 4.36.0, zero `sorry`)]
]

#v(0.8em)

#block(
  inset: (x: 18pt, y: 10pt),
  fill: luma(246),
  radius: 3pt,
)[
  *Abstract.* Can quantum circuits replace initialized ("clean") auxiliary workspace with uninitialized ("catalytic") qubits whose arbitrary state—and external entanglement—must be restored at the end of the computation? Folkertsma, Mertz, Strelchuk, and Subramanian @FMSS26 recently proved that all Clifford circuits, semi-Clifford circuits, and fixed-level diagonal gates in the Clifford hierarchy achieve full logarithmic depth reduction with *zero* clean auxiliary qubits ($s = 0$), and posed *Conjecture 1 (Space Collapse)*: whether every universal quantum circuit of size $T$ and clean auxiliary space $a$ admits a polynomial-size catalytic implementation without clean auxiliary workspace.

  We establish a sharp two-sided boundary across the Clifford/non-Clifford divide, accompanied by a self-contained, zero-`sorry` Lean 4.36.0 formalization (`PvPCore`). On the constructive side, we show that even $s = 1$ clean qubit and $c = 1$ catalytic qubit ($2$ qubits total) strictly outperform classical reversible catalysis at identical space: a $4$-query Controlled-Hadamard commutator over $O(4, ZZ[1/sqrt(2)])$ evaluates arbitrary height-$h$ binary `AND` trees with exact Pauli-basis restoration, whereas classical $S_4 = "AGL"(2, FF_2)$ permutations are affine-locked. On the obstruction side, we prove *Clean-Purity Monogamy* in both exact and bounded-error regimes:
  1. *Exact Unitary Regime ($epsilon = 0$):* For any circuit on $s$ clean qubits and *arbitrary* $c >= 0$ catalytic qubits satisfying exact catalytic restoration, every rank-$r$ clean observable ($r <= 2^s - 1$) has real Hessian rank at most $2r <= 2(2^s - 1)$ at every zero, forcing $s >= h + 1$ clean qubits on height-$h$ binary non-Clifford Quantum OR trees independently of both $c$ and gate count $T$.
  2. *Bounded-Error & Black-Box Regime:* Extending Shao's tracial sensitivity framework @Shao26 to $s$ clean and $c$ catalytic qubits—even when $m - s$ of an $m$-qubit phase oracle's address wires are supplied directly by the catalytic register—we show via Schatten-$1$/Hölder duality that the $2^c$ catalyst dimension cancels identically: $|partial_(x_i) p(x)| <= 2 T dot 2^(s - m)$ and $L_(1,2)(p) <= T^2 dot 2^s$. Consequently, $2$-Forrelation requires $T = Omega(2^((m - 2s)/4))$ queries, refuting the black-box relativization of Folkertsma et al.'s Space Collapse Conjecture (even without depth restrictions) and proving that Williams's classical $"TIME"[t] subset.eq "SPACE"[O(sqrt(t log t))]$ compression @Wil25 cannot relativize to wide linear-gate quantum circuits ($"BQTIME"[t]^O subset.eq.not "BQCSPACE"[o(t), infinity]^O$).
]

= Introduction

Auxiliary workspace is a foundational resource in both classical and quantum circuit synthesis, trading additional memory for parallel depth reduction or succinct intermediate state representation. Standard quantum circuit compilers assume that auxiliary qubits are *clean*—initialized in $|0 chevron.r$—whereas physical processors frequently hold idle qubits storing live entangled states that cannot be erased. In the *catalytic* model introduced classically by Buhrman, Cleve, Koucký, Loff, and Speelman @BCK14 and lifted to quantum computation by Buhrman et al. @BFM25, an algorithm acts on an $s$-qubit clean register $cal(H)_S$ (initialized in $|0^s chevron.r$ or holding an $n$-qubit input $|psi chevron.r$) alongside a $c$-qubit catalytic work register $cal(H)_C$ in an *arbitrary* unknown state $|tau chevron.r$, subject to the restoration requirement
$ C (|psi chevron.r_S tensor |tau chevron.r_C) = (U |psi chevron.r_S) tensor |tau chevron.r_C quad forall |psi chevron.r_S in cal(H)_S, forall |tau chevron.r_C in cal(H)_C. $ <eq:cat-def>

Classically, catalytic memory exhibits dramatic compression power: determinant and shortest distance admit simultaneous sublinear/near-linear catalytic space and polynomial time @CDS26, and Cook–Mertz tree evaluation underpins Williams's theorem $"DTIME"[t] subset.eq "DSPACE"[O(sqrt(t log t))]$ @Wil25. Quantumly, Folkertsma, Mertz, Strelchuk, and Subramanian @FMSS26 recently demonstrated that every $n$-qubit Clifford circuit, semi-Clifford unitary, and fixed-level diagonal gate in the Clifford hierarchy $cal(C)_k$ admits an $O(log n)$-depth catalytic compilation using *zero* clean auxiliary qubits. Motivated by these collapses, Section 1.3 of @FMSS26 poses the following central open problem:

#block(
  inset: (x: 12pt, y: 7pt),
  stroke: (left: 1.5pt + luma(120)),
)[
  *Conjecture 1 of Folkertsma–Mertz–Strelchuk–Subramanian @FMSS26 (Space Collapse).* _Every $n$-qubit unitary $U$ with a size $T_0$, depth $d$, clean auxiliary space $a$ implementation over a universal gate set $cal(G)$ has a corresponding catalytic implementation (with zero clean auxiliary qubits) of size $"poly"(T_0)$, depth $d dot "polylog"(T_0)$, and catalytic space $"poly"(n, T_0, a)$._
]

In this paper we prove that once computation crosses from the Clifford hierarchy and polynomial-dimension logspace linear algebra into universal non-Clifford fan-in, clean Hilbert-space purity satisfies a strict *monogamy law* that catalytic registers cannot bypass. Specifically:
- *Black-box / relativized Space Collapse fails exponentially* (even dropping the depth bound completely and allowing unbounded catalytic space $c -> infinity$ and bounded-error approximation).
- *Exact unitary catalytic synthesis ($epsilon = 0$)* obeys a finite-dimensional real Hessian-rank ceiling $"rank"_RR H_F(x_0) <= 2(2^s - 1)$ independent of $c$ and gate count $T$, forcing $s >= h + 1$ clean qubits on height-$h$ Quantum OR trees.
- *Constant-space quantum catalysis ($s = 1, c = 1$) nonetheless strictly beats classical reversible space* on classical binary `AND` trees via non-commuting Giles–Selinger @GS13 orthogonal commutators over $ZZ[1/sqrt(2)]$.

#figure(
  table(
    columns: (1.5fr, 1.4fr, 1.5fr, 1.5fr),
    inset: 6pt,
    align: (left, left, left, left),
    [*Computational Regime*], [*Clean Space $s$*], [*Catalytic Power*], [*Governing Mechanism*],
    [Clifford, Semi-Clifford, Fixed $cal(C)_k$ @FMSS26], [$a = 0$ clean ancillas], [Full $O(log n)$-depth collapse], [Finite-degree $FF_2$ phase cancellation],
    [Quantum Logspace ($"PromiseBQL"$) + @CDS26], [$O(log N)$ classical], [$"PromiseBQL" subset.eq "PromiseCLP"$], [$O(N)$-dim unitary via $"Det" in "CLP"$],
    [Exact $s = 1, c = 1$ `CH`-Commutator (§2)], [$s = 1$ clean qubit], [Arbitrary height-$h$ classical `AND` tree], [$O(4, ZZ[1/sqrt(2)]) backslash S_4$ commutator],
    [Universal Non-Clifford / Oracle (§3–§4)], [$s >= h+1$ (exact); $T^2 2^s = Omega(2^(m/2))$], [*Exponential barrier* (for all $c >= 0$)], [Hessian rank $<= 2(2^s - 1)$ & Schatten-$1$/Hölder cancellation],
  ),
  caption: [Four-regime phase diagram of quantum and classical catalytic space established in this work and recent literature.],
) <tab:phase>

= Constructive Constant-Space Quantum Catalysis vs. Classical Decoupling

Before proving our impossibility theorems, we show that quantum catalysis is genuinely non-trivial at constant clean memory ($s = 1, c = 1$) and isolate why classical permutation gates fail in the same regime.

== Specht Zero-Sum Decoupling & BCKLS Trajectory Bounds for Classical Gates

Let $cal(H)_S tensor cal(H)_C tilde.equiv CC^2 tensor CC^C$ represent $1$ clean bit/qubit paired with a $C$-state catalyst ($C = 2^c$). Any classical reversible circuit acts as a permutation matrix $P in S_(2 C)$. Decompose $RR^C = RR bold(1)_C ⊕ V_"Specht"$, where $V_"Specht" = {v in RR^C : sum_(tau = 0)^(C-1) v_tau = 0}$ is the $(C - 1)$-dimensional zero-sum Specht module.

#proposition(title: "Specht Decoupling & BCKLS Halting; CatalyticMonogamy.lean")[
  1. For every permutation $P in S_(2 C)$, the Heisenberg observable $P^T (Z_0 tensor I_C) P$ remains strictly diagonal with diagonal entries in ${plus.minus 1}$, locking its trace over $I_2 tensor (I_C / C)$ to rational cardinality counts (`dqc1ZTraceRaw_permMatProd_eq`).
  2. Under exact catalytic output invariance ($f(b, tau) = g(b)$ independent of $tau$), every classical trajectory decouples identically from $V_"Specht"$ (`strictlyCatalytic_specht_decoupled`).
  3. In any deterministic catalytic machine with $S$ clean states and $C$ catalyst states restoring $tau$ upon halting at first-hit step $T(tau)$, the map $(tau, t) |-> "state"(tau, t)$ ($0 <= t <= T(tau)$) is globally injective into $S times C$, yielding $sum_(tau) (T(tau) + 1) <= S C$, existence of a fast catalyst $T(tau_*) < S$, and the Las Vegas Markov bound $2 dot |{tau : T(tau) >= 2 S}| <= C$ (`bckls_expected_halting_time_le`, `bckls_markov_2S_le`).
]

== Exact $2$-Qubit Quantum Catalytic `AND` Tree (`chAndTree_correct`)

At $s = 1, c = 1$ ($2$ total wires), the classical reversible group $S_4 = "AGL"(2, FF_2)$ consists exclusively of affine transformations over $FF_2$, making nonlinear `AND` impossible without dirtying the catalyst. Passing to the exact Giles–Selinger dyadic orthogonal group $O(4, ZZ[1/sqrt(2)])$ breaks this affine barrier:

#theorem(title: "Constant-Space Quantum Catalytic AND Tree; CatalyticMonogamy.lean")[
  Let $"CH"_(0,1) = |0 chevron.r chevron.l 0| tensor I_2 + |1 chevron.r chevron.l 1| tensor H$ and conjugate by $H tensor I_2$ mixed with $"SWAP"$ to form the symmetric orthogonal involution $W = "SWAP" dot (H tensor I_2) dot "CH"_(0,1) dot (H tensor I_2) dot "SWAP" in O(4, ZZ[1/sqrt(2)])$. For any Boolean inputs $x_1, x_2 in {0, 1}$ given as bit-flip gates $I_2 tensor X^(x_i)$ on wire $1$, the $4$-query group commutator
  $ G(x_1, x_2) := (I_2 tensor X^(x_1)) dot W (I_2 tensor X^(x_2)) W^T dot (I_2 tensor X^(x_1)) dot W (I_2 tensor X^(x_2)) W^T $
  satisfies $G(x_1, x_2) = X^(x_1 and x_2) tensor I_2$ *exactly* over $ZZ[1/sqrt(2)]$, restores all $16$ real two-qubit Pauli operators on the catalyst wire (`ch_commutator_s1_c1_restores_all_real_paulis`), and recursively evaluates arbitrary height-$h$ binary `AND` trees on $2^h$ variables using *only $s = 1$ clean qubit and $c = 1$ catalytic qubit* (`chAndTree_correct`, `chAndTree_restores_catalyst`).
]

#proof[
  Direct calculation in $ZZ[1/sqrt(2)]$ (mechanically verified by kernel reduction over `Mat 4 4 Dyadic` in `CatalyticMonogamy.lean`) shows $W^T = W$, $W^2 = I_4$, and $W (I_2 tensor X) W = "CNOT"_(1 -> 0) dot "CZ"_(0,1)$ up to wire order; taking the group commutator with $I_2 tensor X^(x_1)$ cancels the diagonal phase kickback when $x_1 = 0$ or $x_2 = 0$ and leaves $X tensor I_2$ exclusively when $x_1 = x_2 = 1$. Since wire $0$ and wire $1$ play symmetric roles once swapped, recursively replacing leaf queries $I_2 tensor X^(x_i)$ by height-$(h-1)$ commutators swapped onto wire $1$ preserves exact tensor-product decoupling $X^("TreeAND"(x)) tensor I_2$ at every level $h >= 1$.
]

*Why doesn't this collapse arbitrary quantum trees to $O(1)$ clean qubits?* Because the `CH` commutator requires its sub-circuits to act as diagonal/permutation involutions in a *single* shared basis: inserting an intermediate Hadamard gate shatters catalytic restoration (`ch_commutator_s1_c1_shatters_on_hadamard`). Section 3 proves that this obstruction is universal.

= Exact Unitary Clean-Purity Monogamy ($epsilon = 0$)

Consider now any parameterized family of circuits $C(x)$ ($x in RR^K$) acting on $s$ clean qubits $cal(H)_S$ ($dim cal(H)_S = 2^s$) and *arbitrary* $c >= 0$ catalytic qubits $cal(H)_C$ ($dim cal(H)_C = 2^c$) that satisfy exact catalytic restoration at $|0^s chevron.r$:
$ C(x) (|0^s chevron.r_S tensor |tau chevron.r_C) = |phi.alt(x) chevron.r_S tensor |tau chevron.r_C quad forall |tau chevron.r_C in cal(H)_C, forall x in RR^K, $ <eq:exact-rest>
with unit vector $|phi.alt(x) chevron.r_S in CC^(2^s)$ smooth in $x$. Note that @eq:cat-def immediately implies @eq:exact-rest upon setting $|psi chevron.r_S = |0^s chevron.r_S$, with *zero restriction* on the catalyst size $c$ or total gate count $T$.

#theorem(title: "Arbitrary-Rank Clean-Space Hessian Monogamy; CatalyticMonogamy.lean")[
  Suppose $C(x)$ satisfies @eq:exact-rest on $s$ clean qubits and $c >= 0$ catalytic qubits, and let $Pi_S$ be any Hermitian projector of rank $r$ on $cal(H)_S$ orthogonal to $|phi.alt(x_0) chevron.r$ ($1 <= r <= 2^s - 1$), defining the acceptance observable $F(x) := chevron.l phi.alt(x) | Pi_S | phi.alt(x) chevron.r >= 0$ with $F(x_0) = 0$. Then the real $K times K$ Hessian matrix $H_F (x_0) = (partial^2 F / partial x_p partial x_q)_(x = x_0)$ factors as $H_F (x_0) = 2 J^T J$ for a real $(2 r) times K$ Jacobian $J$, forcing
  $ "rank"_RR H_F (x_0) <= 2 r <= 2 (2^s - 1) $
  independently of $c$ and $T$. In particular, no circuit with $2(2^s - 1) < K$ can realize a non-degenerate positive diagonal Hessian $H_F (x_0) = "diag"(d_1, ..., d_K)$ ($d_p > 0$).
]

#proof[
  Because $|tau chevron.r_C$ factors out identically in @eq:exact-rest, tracing out $cal(H)_C$ leaves the pure state $|phi.alt(x) chevron.r in CC^(2^s)$. Choosing an orthonormal basis of $r$ eigenvectors for $Pi_S$, we write $F(x) = sum_(alpha = 1)^r |f_alpha (x)|^2 = sum_(alpha = 1)^r ("Re" f_alpha (x))^2 + ("Im" f_alpha (x))^2$ with $f_alpha (x_0) = 0$. Differentiating twice at $x_0$, all second-derivative terms $f_alpha (x_0) partial^2 bar(f)_alpha (x_0)$ vanish identically, leaving $H_F (x_0) = 2 J^T J$ where $J in RR^(2r times K)$ stacks $nabla "Re" f_alpha (x_0)$ and $nabla "Im" f_alpha (x_0)$. Whenever $2r < K$, constructive Bareiss/Schur Gaussian elimination over $ZZ$ (or $RR$) produces a nonzero vector $v != 0$ with $J v = 0$ (`exists_nonzero_kernel_int`, proved in `CatalyticMonogamy.lean` without `Classical.choice`), yielding $v^T H_F (x_0) v = 2 norm(J v)_2^2 = 0$, contradicting $sum_p d_p v_p^2 > 0$ (`no_r_by_m_pos_diag_gram_int`).
]

Applying Theorem 3 to the height-$h$ binary Quantum OR tree on $2^h$ two-qubit / SU(2) leaf gates ($K = 3 dot 2^h$ real parameters, or $K = 2 dot (2^(h+1) - 1)$ non-degenerate quadratic modes across the internal binary fan-in nodes, where $F(0) = 0$ and $H_F (0) succ 0$ on $2(2^(h+1) - 1)$ orthogonal directions) yields:

#corollary(title: "Zero Catalytic Compression for Exact Quantum OR Trees; quantum_or_tree_clean_space_bound")[
  Every exact quantum catalytic implementation of the height-$h$ binary Quantum OR tree requires $2(2^s - 1) >= 2(2^(h+1) - 1)$, hence
  $ s >= h + 1 $
  clean qubits, regardless of how many catalytic qubits $c$ or gates $T$ are permitted. Moreover, $s = h + 1$ with $c = 0$ is tight (`quantum_or_tree_jacobian_tight`).
]

= Bounded-Error $"BQCSPACE"$ Lower Bounds & Relativized Space Collapse Failure

A natural objection to §3 is that @FMSS26 allows bounded-error or $epsilon$-approximate synthesis (as in their Theorem 2 for $epsilon$-approximate multi-qubit Toffoli), where exact decoupling @eq:exact-rest might be relaxed. Worse still, when clean space $s$ is smaller than an $m$-qubit phase oracle's width ($s < m$), the oracle $O_x = "diag"((-1)^(x_i))_(i in {0,1}^m)$ *must* take $m - s$ of its address wires directly from the catalytic register $cal(H)_C$. Does catalytic addressing inflate query sensitivity by $2^c$?

We prove that the $2^c$ catalyst Hilbert dimension *cancels identically* in Schatten-$1$/$infinity$ duality.

#theorem(title: "Catalytic Tracial Sensitivity & Space-Time Trade-Off; SensitivityBounds.lean")[
  Let $C^O_x$ be any quantum algorithm on $s$ clean qubits and $c$ catalytic qubits ($s + c >= m$) making $T$ queries to an $m$-qubit phase oracle $O_x$ ($N = 2^m$, $x in {-1, +1}^N$, where $O_x$ acts on $m$ wires spanning clean and catalytic registers). Suppose that for every basis state $|tau chevron.r in {0, 1}^c$, $C^O_x$ accepts $x in cal(Y)_"YES"$ with probability $>= 2/3$ and $x in cal(Y)_"NO"$ with probability $<= 1/3$. Initializing the catalyst in the maximally mixed state $rho_0 = |0^s chevron.r chevron.l 0^s| tensor (I_(2^c) / 2^c)$ preserves this $>= 2/3$ vs. $<= 1/3$ acceptance gap without measuring catalyst restoration, and its multilinear acceptance polynomial $p : [-1, 1]^N -> [0, 1]$ of degree $<= 2 T$ satisfies:
  1. *Coordinate Derivative Cap:* For every $i in [N]$ and $z in [-1, 1]^N$, $|partial_(z_i) p(z)| <= (2 T dot 2^s) / N$, so $max_(z in {-1,1}^N) sum_(i=1)^N |partial_(z_i) p(z)| <= 2 T dot 2^s$.
  2. *Level-$2$ Fourier Weight Cap:* $L_(1,2)(p) := sum_(|S| = 2) |hat(p)(S)| <= O(T^2 dot 2^s)$.
  3. *Unconditional $"BQCSPACE"[s, c]$ Trade-Offs:*
     $ T dot 2^s = Omega(N) " on " "OR"_N, wide T^2 dot 2^s = Omega(sqrt(N)) " on " 2"-Forrelation" $
     (`bqcspace_or_tradeoff_nat`, `bqcspace_forrelation_tradeoff_nat`), for *all* $c >= 0$.
]

#proof[
  Write $p(z) = "Tr"(M U_T O(z) U_(T-1) dots.c O(z) U_0 rho_0 U_0^dagger dots.c U_T^dagger)$ where $0 <= M <= I_(2^(s+c))$ is the output measurement projector and $O(z) = sum_(i=0)^(N-1) z_i P_i$ with $P_i = |i chevron.r chevron.l i|_m tensor I_(2^(s+c-m))$. Notice two simultaneous facts:
  - The initial state satisfies operator-norm bound $norm(rho_0)_"op" = 2^(-c)$.
  - Each $m$-qubit coordinate projector acts trivially on the remaining $s + c - m$ wires, so its Schatten-$1$ (trace) norm is $norm(P_i)_1 = 2^(s + c - m) = 2^(s + c) / N$.
  Differentiating $p(z)$ with respect to $z_i$ via the $2 T$-term product rule (cycling $P_i$ to the front of each trace term and bounding the remaining product of unitaries, contractions $norm(O(z))_"op" <= 1$, $norm(M)_"op" <= 1$, and $rho_0$ in operator norm via Hölder's inequality $|"Tr"(P_i A)| <= norm(P_i)_1 norm(A)_"op"$), the $2^c$ factors cancel identically:
  $ |partial_(z_i) p(z)| <= 2 T dot norm(P_i)_1 dot norm(rho_0)_"op" = 2 T dot 2^(s + c - m) dot 2^(-c) = (2 T dot 2^s) / N. $
  Summing over $i in [N]$ gives $sum_i |partial_(z_i) p(z)| <= 2 T dot 2^s$. Integrating along coordinate edges on $"OR"_N$ yields $1/3 <= 2 T dot 2^s / N$ (`bqcspace_or_tradeoff_nat`). For $2$-Forrelation @AA15, plugging the sensitivity cap $S := 2 T dot 2^s$ and degree $d <= 2 T$ into Shao's level-$2$ Fourier inequality @Shao26 ($L_(1,2)(p) <= O(d dot S) = O(T^2 dot 2^s)$) against the Aaronson–Ambainis Forrelation gap $Omega(1) <= L_(1,2)(p) / sqrt(N)$ yields $T^2 dot 2^s = Omega(sqrt(N))$ (`bqcspace_forrelation_tradeoff_nat`).
]

== Relativized Refutation of Quantum Space Collapse (`arXiv:2609.40144`, Conjecture 1)

We now connect Theorem 5 directly to Conjecture 1 of Folkertsma, Mertz, Strelchuk, and Subramanian @FMSS26 and Williams's classical time-space compression @Wil25.

#corollary(title: "Relativized Failure of Quantum Space Collapse & Sublinear Time-Space Compression")[
  1. *Wide Linear-Gate Time-Space Barrier:* Relative to the $2$-Forrelation phase oracle $O = (O_f, O_g)$ on $m$ wires ($N = 2^m$), $2$-Forrelation lies in $"BQTIME"[O(m)]^O$ using $s = m$ clean qubits and $c = 0$ catalytic qubits, yet requires $s = Omega(m)$ clean qubits for every $"poly"(m)$-time quantum catalytic algorithm regardless of $c$:
     $ "BQTIME"[t]^O subset.eq.not "BQCSPACE"[o(t), infinity]^O quad (t = Theta(m)). $
  2. *Black-Box Refutation of Space Collapse (@FMSS26, Conjecture 1):* For every $m >= 1$ and target diamond-norm error $epsilon = 2^(-m^2)$, there exists an oracle-relative family of $1$-qubit unitaries $U_(f,g) = Z^("Forr"(f,g)) in U(2)$ ($n = 1$ input qubit) implementable to accuracy $epsilon$ in circuit size $T_0 = O(m^3)$, depth $O(log m)$, and $a = O(m^3)$ *clean* auxiliary qubits (via $O(m^2)$ parallel $2$-Forrelation copies, majority phase kickback onto the $1$-qubit input, and Bennett uncomputation), such that *every* catalytic circuit on $n = 1$ input qubit and *arbitrary* $c >= 0$ catalytic qubits approximating $U_(f,g) tensor I_(2^c)$ within operator error $<= 1/6$ (even up to an arbitrary oracle-dependent global phase $e^(i theta)$, cf. @FMSS26[Lemma 4]) requires
     $ T = Omega(2^(m / 4)) = 2^(Omega(T_0^(1/3))) $
     gates/queries—exponentially violating $"poly"(T_0)$ even with no depth bound and unlimited catalytic space.
]

#remark(title: "What Remains Open in White-Box Unrelativized Circuits")[
  As emphasized by Blanc, Docter, Strassle, and Tan @BDST26 and Aaronson, Bouland, Docter, and Nehoran @ABDN26, black-box phase-oracle separations rule out *relativizing* compilers (note that @FMSS26's Clifford compiler is black-box in the symplectic matrix and uses algebraic cancellation that cannot extend across non-Clifford Hadamard-phase alternations). In the *white-box* unrelativized setting—where an $n$-qubit circuit of polynomial size $T_0 = "poly"(n)$ already acts on $n$ clean input qubits—eliminating $a = "poly"(n)$ extra clean auxiliary qubits down to $a = 0$ (leaving the $n$ input qubits themselves clean) hits $s_"clean" = n$, where $2^n$ clean Hilbert dimension is already present! Thus, for $n$-input-qubit unitaries with $a = "poly"(n)$ ancillas, our clean-purity wall rules out compressing total clean qubits *below* the active unitary rank (such as $n = O(1)$ output wires with $a = m$ clean ancillas), while pinpointing the exact regime $n = Theta(a)$ where white-box algebraic structure would have to carry any surviving catalytic depth compiler.
]

= Mechanized Verification Index (`lean/PvPCore`)

All finite-dimensional algebraic, polynomial, and combinatorial theorems in this paper are mechanically checked in *Lean 4.36.0* (`lean/PvPCore/`, zero external dependencies, zero `sorryAx`, audited via `#print axioms` in `PvPCore/AxiomAudit.lean`):

#figure(
  table(
    columns: (1.5fr, 1.9fr, 1.4fr),
    inset: 5.5pt,
    align: (left, left, left),
    [*Paper Result*], [*Lean 4 Theorem Identifier*], [*Module & Axioms*],
    [Dyadic $ZZ[1/sqrt(2)]$ closure & gate orthogonality], [`Dyadic.*`, `hadamard2_orthogonal`, `toffoli8_orthogonal`], [`Dyadic.lean` (std)],
    [Classical `DQC1` cardinality collapse], [`dqc1AcceptRaw_permMatProd_eq_card`, `no_classical_perm_matches_ctrlH4`], [`Catalytic.lean` (std)],
    [Specht decoupling & Heisenberg diagonalization], [`perm_heisenberg_z0_diagonal`, `strictlyCatalytic_specht_decoupled`], [`CatalyticMonogamy.lean` (std)],
    [BCKLS disjoint trajectories & Markov tail], [`bckls_trajectory_injective`, `bckls_expected_halting_time_le`, `bckls_markov_2S_le`], [`CatalyticMonogamy.lean` (std)],
    [Exact $s=1, c=1$ `CH`-commutator `AND` tree], [`ch_commutator_s1_c1_and_exact`, `chAndTree_correct`, `chAndTree_restores_catalyst`], [`CatalyticMonogamy.lean` (std)],
    [Constructive $r times (r+1)$ integer kernel & Gram no-go], [`exists_nonzero_kernel_int`, `no_r_by_m_pos_diag_gram_int`], [`CatalyticMonogamy.lean` (no `Choice`)],
    [Height-$h$ Quantum OR $s >= h+1$ & tightness], [`quantum_or_tree_clean_space_bound`, `quantum_or_tree_jacobian_tight`], [`CatalyticMonogamy.lean` (no `Choice`)],
    [Bounded-error `BQCSPACE` OR & $2$-Forrelation bounds], [`bqcspace_or_tradeoff_nat`, `bqcspace_forrelation_tradeoff_nat`], [`SensitivityBounds.lean` (no `Choice`)],
  ),
  caption: [Correspondence between mathematical theorems and `#print axioms`-verified Lean 4.36.0 declarations.],
)

#bibliography("refs.bib", title: "References", style: "association-for-computing-machinery")
