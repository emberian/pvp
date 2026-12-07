#set document(
  title: "Limits on Quantum Catalytic Space Collapse: Uniform Oracle Separations and Two-Qubit Commutator Trees",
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
#let ket(x) = $|#x chevron.r$
#let bra(x) = $chevron.l #x|$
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
  *#kind #context thmcounter.display()#if title != none [ (#title)].* #body
]

#let theorem(title: none, body) = thmbox("Theorem", title, body)
#let lemma(title: none, body) = thmbox("Lemma", title, body)
#let proposition(title: none, body) = thmbox("Proposition", title, body)
#let corollary(title: none, body) = thmbox("Corollary", title, body)
#let definition(title: none, body) = thmbox("Definition", title, body)
#let example(title: none, body) = thmbox("Example", title, body)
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
  #text(size: 16pt, weight: "bold")[
    Limits on Quantum Catalytic Space Collapse:\
    Uniform Oracle Separations and Two-Qubit Commutator Trees
  ]
  #v(0.6em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.2em)
  #text(size: 9.5pt, fill: luma(90))[December 2026 · companion Lean 4 developments: `lean/PvPCore`, `lean-bridge/PvPBridge`]
]

#v(0.8em)

#block(
  inset: (x: 18pt, y: 10pt),
  fill: luma(246),
  radius: 3pt,
)[
  *Abstract.* Folkertsma, Mertz, Strelchuk and Subramanian @FMSS26 showed that Clifford, semi-Clifford and fixed-level diagonal Clifford-hierarchy circuits have fast catalytic implementations with no clean ancillas, and conjectured (their Conjecture 1, _space collapse_) that every circuit of size $T_0$ with $a$ clean ancillas has a catalytic implementation of size $"poly"(T_0)$. We record three facts about the limits of this conjecture.

  + *Uniform relativized space collapse fails at two rungs.* Relative to _controlled_ phase oracles on $m$ address bits ($N = 2^m$): (i) on the _total_ Dictator family $U_x = Z^((1 - x_0)\/2)$ ($x in {-1, 1}^N$), one controlled oracle query with $a = m$ clean ancillas in $ket(0^m)$ implements $U_x$ _exactly_ ($delta = 0$, depth $1$, zero non-oracle gates, no promise), whereas every catalytic oracle circuit with $s$ clean qubits and any number $c$ of catalytic qubits that $1\/6$-implements the family makes $T >= 2^(m - s)\/12$ queries (refuting uniform relativized space collapse even for exact, total clean circuits in the wide-oracle $T_0 < m$ regime); and (ii) in the sublinear-query-length regime $m << sqrt(t log t)$ of Williams @Wil25, 2-Forrelation under the Girish–Raz–Zhan promise @GRZ21 has clean oracle circuits of size $T_0 = Theta(m^5)$, depth $O(log m)$ and error $2^(-Omega(m^2))$ (and sequential time $t = Theta(m^3)$), whereas every $1\/6$-accurate catalytic circuit satisfies $T^2 dot 2^s = Omega(2^(m\/2))$; at $s = O(1)$, $T = 2^(Omega(T_0^(1\/5)))$. Both lower bounds transfer Shao's DQC#sub[1]/DQC#sub[$s$] sensitivity bound @Shao26 by convexity over the maximally mixed catalyst. Conjecture 1 itself, which is non-uniform (white-box), is not refuted; @sec:gap analyzes the surviving shield and secondary regime-specific barriers.
  + *Two-wire commutator trees.* One clean and one catalytic qubit evaluate every De Morgan formula of depth $h$ exactly, as the phase-exact unitary $X^(f(x)) tensor I$, with $4^h$ bit-flip queries and gates over $ZZ[1\/sqrt(2)]$. This is a phase-exact, catalytic form of the Barrington @Bar89 and Ablayev–Moore–Pollett @AMP02 constructions. With bit-flip queries, one wire (quantum, phase-exact) or two classical wires compute only $FF_2$-affine functions; three classical wires suffice.
  + *Output tangent rank.* Under exact restoration, the clean register carries a pure state, so a smooth state-preparation family has Hessian rank at most $2(2^s - 1) = dim_RR CC P^(2^s - 1)$ at a zero of any acceptance observable. This bounds the clean _output_ register, tightly, and says nothing about the clean ancillas of Conjecture 1.
]

= Introduction

In the catalytic model of Buhrman, Cleve, Koucký, Loff and Speelman @BCK14, lifted to quantum computation by Buhrman et al. @BFM25, a computation has a clean register (initialized, or holding the input) and a catalytic register in an arbitrary unknown state that must be returned intact. For unitary synthesis, Folkertsma et al. @FMSS26[Def. 5] require of a circuit $C$ implementing an $n$-qubit unitary $U$ with a catalytic work register $W$:
$ C (ket(psi)_I tensor ket(tau)_W) = (U ket(psi)_I) tensor ket(tau)_W quad "for all" ket(psi)_I, ket(tau)_W, quad "i.e." quad C = U tensor I_W, $ <eq:cat-def>
possibly up to one global phase $e^(i theta)$ independent of input and work state. They prove that every $n$-qubit Clifford circuit, semi-Clifford unitary and fixed-level diagonal gate in the Clifford hierarchy has an $O(log n)$-depth catalytic implementation with no clean ancillas, and ask whether this extends to all circuits:

#block(
  inset: (x: 12pt, y: 7pt),
  stroke: (left: 1.5pt + luma(120)),
)[
  *Conjecture 1 of @FMSS26 (space collapse).* _Every $n$-qubit unitary $U$ with a size $T_0$, depth $d$, space $a$ implementation over a universal gate set $cal(G)$ has a corresponding catalytic implementation of size $"poly"(T_0)$, depth $d dot "polylog"(T_0)$, and catalytic space $"poly"(n, T_0, a)$._
]

(We write $T_0$ for what @FMSS26 calls the size $s$, and reserve $s$ for clean qubits.) Here "space $a$ implementation" means _exact_ implementation with $a$ clean ancillas returned exactly to $ket(0^a)$, over a fixed finite gate set of bounded fan-in.

*Results.* @tab:summary summarizes what we prove; the paragraphs below give the precise status of each item.

#figure(
  table(
    columns: (1.45fr, 1.2fr, 1.55fr, 1.1fr),
    inset: 6pt,
    align: (left, left, left, left),
    [*Setting*], [*Clean resources*], [*What catalysis achieves*], [*Source*],
    [Clifford, semi-Clifford, fixed $cal(C)_k$ diagonal], [$a = 0$], [$O(log n)$-depth catalytic implementation], [@FMSS26],
    [De Morgan formulas of depth $h$, bit-flip queries], [$s = 1$, $c = 1$ qubit; or $3$ classical bits], [exact, $4^h$ queries (phase-exact needs $>= 2$ wires)], [@sec:trees; @Bar89 @AMP02],
    [Total Dictator, controlled phase oracle ($T_0 = 1 < m$)], [any $c$], [$T dot 2^s >= 2^m\/12$ vs. exact clean $T_0 = 1, a = m, delta = 0$], [@sec:oracle; @Shao26],
    [Promise 2-Forrelation ($m = t^(1\/3) << sqrt(t log t)$)], [any $c$], [$T^2 2^s = Omega(2^(m\/2))$ vs. clean $T_0 = Theta(m^5)$ / $"BQTIME"[O(m^3)]$], [@sec:oracle; @Shao26 @GRZ21],
    [Exact pure-state output families], [$s$ clean output qubits], [tangent rank $<= 2(2^s - 1)$, tight], [@sec:tangent],
  ),
  caption: [Summary. $s$ counts all clean qubits, including input/output qubits; $c$ counts catalytic qubits.],
) <tab:summary>

+ *Uniform oracle separations (@sec:oracle).* The lower-bound technique is not new. Restoration is never used in the lower bound: a catalytic algorithm that is correct for every computational-basis catalyst is correct on the maximally mixed catalyst, which is the DQC#sub[$s$] query model with $s$ clean qubits. Shao @Shao26[Thm. 2.4] proves the coordinate-sensitivity bound for DQC#sub[1], with the oracle allowed to act on the maximally mixed register, and notes the extra factor $2^k$ for DQC#sub[$k$] @Shao26[Rem. 2.2]; Girish @Gir26 obtained Fourier-growth bounds for DQC#sub[$k$]. Our contribution is the two-rung framing (Definition 7): first, a _total_, _exact_ ($delta = 0$) refutation via $"Dictator"_0$ in the wide-oracle ($T_0 = 1 < m$) regime, knocking out both exactness and promise objections there; second, a sublinear-query-length ($m = t^(1\/3) << sqrt(t log t)$) refutation via 2-Forrelation where $m$-bit addresses are classically free under Williams @Wil25 yet catalytic clean space $s = o(m)$ still fails exponentially.
+ *Commutator trees (@sec:trees).* The commutator method is Barrington's @Bar89 (see also Ben-Or and Cleve @BOC92), and one-qubit quantum branching programs already accept $"NC"^1$ exactly @AMP02. What we add is a phase-exact catalytic version on two real wires, machine-checked in Lean, and the small observation that phase-exactness forces at least two wires.
+ *Output tangent rank (@sec:tangent).* A dimension count. We include it because it is the correct form of a bound that is easy to misstate: it constrains the clean output register of continuous state-preparation families, not Boolean computations (item 2 evaluates OR trees at $s = 1$) and not clean ancillas.

= Two-Wire Commutator Trees <sec:trees>

*Model.* There are two wires: wire $0$ is clean (it starts in $ket(0)$ and holds the output) and wire $1$ is catalytic (it starts in an arbitrary state $ket(tau)$, possibly entangled with an outside register). The input $x in {0, 1}^N$ is accessed through _bit-flip query gates_ $X_w^(x_i)$ on a wire $w$, each of unit cost; since $X^2 = I$, inverse queries are queries. All other gates are fixed real orthogonal matrices over $ZZ[1\/sqrt(2)]$.

*The gadget.* Let $"CH"_(0,1) = ket(0) bra(0) tensor I + ket(1) bra(1) tensor H$ and
$ W = (H tensor I) dot "CH"_(0,1) dot (H tensor I) = ket(+) bra(+) tensor I + ket(-) bra(-) tensor H, $
a symmetric orthogonal involution. For real $2 times 2$ matrices $U_1, U_2$ define the group commutator
$ G(U_1, U_2) = A B A^T B^T, quad A = I tensor U_1, quad B = W (I tensor U_2) W^T. $

#theorem(title: [Two-wire AND gadget and trees; `CatalyticMonogamy.lean`])[
  + For all $x_1, x_2 in {0, 1}$, $G(X^(x_1), X^(x_2)) = X^(x_1 and x_2) tensor I$ exactly (`ch_commutator_s1_c1_and_exact`).
  + For each of the $16$ pairs $(P_1, P_2) in {I, X, Z, X Z}^2$ of single-qubit real Pauli matrices, $G(P_1, P_2)$ restores the catalyst: $G(P_1, P_2) (ket(0) tensor ket(tau)) = ket(phi) tensor ket(tau)$ for a fixed $ket(phi)$ and all $ket(tau)$ (`ch_commutator_s1_c1_restores_all_real_paulis`). Restoration fails for $G(H, X)$ and $G(X, H)$ (`ch_commutator_s1_c1_shatters_on_hadamard`).
  + Define $cal(T)_0 (x) = X^(x_0) tensor I$ and, for $x = (x_L, x_R) in {0,1}^(2^h) times {0,1}^(2^h)$,
    $ cal(T)_(h+1)(x) = A B A^T B^T, $
    with $A = "SWAP" dot cal(T)_h (x_L) dot "SWAP"$ and $B = W dot "SWAP" dot cal(T)_h (x_R) dot "SWAP" dot W^T$.
    Then $cal(T)_h (x) = X^("AND"(x)) tensor I$ for every $h$ and every $x in {0,1}^(2^h)$ (`chAndTree_correct`), the catalyst is restored (`chAndTree_restores_catalyst`), and $cal(T)_h$ makes exactly $4^h = N^2$ queries for $N = 2^h$ leaves.
]

#proof[
  (1) If $x_1 = 0$ or $x_2 = 0$, one of $A, B$ is the identity and the commutator is $I$. Otherwise $B = W (I tensor X) W = ket(+) bra(+) tensor X + ket(-) bra(-) tensor Z$ (as $H X H = Z$), so
  $ A B A^T B^T = ket(+) bra(+) tensor X X X X + ket(-) bra(-) tensor X Z X Z = ket(+) bra(+) tensor I - ket(-) bra(-) tensor I = X tensor I. $
  (2) In general $G(P_1, P_2) = ket(+) bra(+) tensor [P_1, P_2] + ket(-) bra(-) tensor [P_1, H P_2 H]$ with $[P, Q] = P Q P^(-1) Q^(-1)$. Conjugation by $H$ maps real Paulis to real Paulis up to sign, and the group commutator of two Paulis is $plus.minus I$, so $G(P_1, P_2) = (sigma_+ ket(+) bra(+) + sigma_- ket(-) bra(-)) tensor I$ with $sigma_plus.minus in {plus.minus 1}$. For $H$ the commutator $[X, H]$ is not scalar. All three items are also checked over `Mat 4 4 Dyadic` by kernel evaluation.
  (3) By induction, $cal(T)_h (x_L) = X^(a) tensor I$ and $cal(T)_h (x_R) = X^(b) tensor I$ with $a = "AND"(x_L)$, $b = "AND"(x_R)$. Conjugating by $"SWAP"$ gives $A = I tensor X^a$ and $B = W (I tensor X^b) W^T$, and (1) applies. Each of $A, A^T, B, B^T$ contains one copy of a height-$h$ tree, so the query count $Q$ satisfies $Q(h+1) = 4 Q(h)$ and $Q(0) = 1$. Queries act on wire $0$ or wire $1$ according to the parity of their depth; the output is always on wire $0$.
]

#corollary(title: "De Morgan formulas")[
  Let $f$ be computed by a formula of depth $h$ with fan-in-$2$ $and$/$or$ gates whose leaves are literals $x_i$ or $not x_i$. Then the same two-wire construction, with additional fixed gates $X tensor I$, implements $X^(f(x)) tensor I$ exactly with $4^h$ queries, $s = 1$ and $c = 1$. In particular OR trees of every height, and every function in $"NC"^1$ (formula depth $O(log n)$), are computed with $"poly"(n)$ queries.
]

#proof[
  $X^(not b) tensor I = (X tensor I)(X^b tensor I)$, so negating a sub-formula costs one fixed gate on the output wire and keeps the form $X^b tensor I$ that the recursion in Theorem 1(3) requires. By De Morgan, $a or b = not (not a and not b)$, so $X^("OR"(x)) = X dot X^("AND"(not x))$ on wire $0$ (`chOrTree_correct`, `chOrTree_restores_catalyst` in `CatalyticMonogamy.lean`). Push all negations to the leaves and to the outputs of $and$-gates.
]

#proposition(title: "Classical and one-wire baselines")[
  In the bit-flip query model:
  + _One wire._ If a circuit on one qubit (arbitrary fixed gates in $U(2)$) satisfies $U_x = e^(i theta) X^(f(x))$ for all $x$, with $theta$ independent of $x$, then $f$ is affine over $FF_2$.
  + _Two classical wires._ Every circuit of fixed permutations of ${0,1}^2$ and bit-flip queries computes a map $z |-> L z + c(x)$ with $L$ fixed and $c$ affine in $x$ over $FF_2$; so $X^(f(x)) tensor I$ requires $f$ affine.
  + _Three classical wires._ There are fixed permutations $pi, rho, sigma$ of ${0,1}^3$ with $sigma [pi X_0^(x_1) pi^(-1), rho X_0^(x_2) rho^(-1)] sigma^(-1) = X_0^(x_1 and x_2)$, so the recursion of Theorem 1(3) works with three classical wires and the same $4^h$ queries.
]

#proof[
  (1) $det U_x = det(V_0) dots.c det(V_T) dot (-1)^(sum_j x_(i_j))$ where $x_(i_1), x_(i_2), dots$ are the queried variables, while $det(e^(i theta) X^(f(x))) = e^(2 i theta) (-1)^(f(x))$. Hence $(-1)^(f(x))$ equals a constant times $(-1)^(sum_j x_(i_j))$, and $f$ is affine. (2) $S_4 = "AGL"(2, FF_2)$, so every fixed gate is affine, queries are translations, and compositions of affine maps with translations have a fixed linear part and a translation affine in $x$. (3) All fixed-point-free involutions of ${0,1}^3$ are conjugate in $S_8$, and $X_0$ is one. The dihedral group $D_4$ of order $8$ acts regularly on $8$ points; two generating reflections $a, b$ act without fixed points, $a b$ is a rotation of order $4$ (two $4$-cycles), and $[a, b] = (a b)^2$ is again a fixed-point-free involution. Choose $pi, rho$ with $pi X_0 pi^(-1) = a$, $rho X_0 rho^(-1) = b$, and $sigma$ conjugating $(a b)^2$ to $X_0$.
]

So the two-wire gadget is not a separation in query cost from classical reversible computation. The quantum gain is one wire: two quantum wires against three classical ones, at identical query cost. One qubit evaluates $"NC"^1$ exactly only up to an input-dependent phase @AMP02, and by Proposition 3(1) that phase cannot be removed on one wire. Barrington's theorem @Bar89 and its register-machine form @BOC92 are the classical antecedents; in our two-wire gadget the non-solvable group is supplied by $O(4)$ rather than $S_5$.

= Output Tangent Rank Under Exact Restoration <sec:tangent>

Consider a family of circuits $C(x)$, $x in RR^K$, on $s$ clean and $c$ catalytic qubits that restores the catalyst exactly on the clean input $ket(0^s)$:
$ C(x) (ket(0^s) tensor ket(tau)) = ket(phi(x)) tensor ket(tau) quad "for all" ket(tau) "and all" x, $ <eq:exact-rest>
with $ket(phi(x)) in CC^(2^s)$ smooth in $x$. By @eq:cat-def this holds for every exact catalytic implementation, with $ket(phi(x)) = U(x) ket(0^s)$. In the terms of @FMSS26, $s = n + a$ counts input/output qubits together with clean ancillas.

#proposition(title: "Tangent rank")[
  Let $Pi$ be an orthogonal projector of rank $r$ on $CC^(2^s)$ with $Pi ket(phi(x_0)) = 0$, and $F(x) = bra(phi(x)) Pi ket(phi(x))$. Then $H_F (x_0) = 2 J^T J$ for a real $2r times K$ matrix $J$, so
  $ "rank" H_F (x_0) <= 2 r <= 2(2^s - 1) = dim_RR CC P^(2^s - 1), $
  independently of $c$ and of the gate count.
]

#proof[
  Choose an orthonormal basis $e_1, dots, e_r$ of the range of $Pi$ and write $F = sum_alpha |f_alpha|^2$ with $f_alpha = chevron.l e_alpha | phi(x) chevron.r$ and $f_alpha (x_0) = 0$. Differentiating $("Re" f_alpha)^2 + ("Im" f_alpha)^2$ twice at $x_0$, the terms containing $f_alpha (x_0)$ vanish, leaving $H_F (x_0) = 2 J^T J$ where the rows of $J$ are $nabla "Re" f_alpha (x_0)$ and $nabla "Im" f_alpha (x_0)$. Since $e_alpha perp phi(x_0)$, these rows are coordinates of the tangent vector of $[phi]$ in $T_([phi(x_0)]) CC P^(2^s - 1)$.
]

#example(title: "Star circuits; the bound is tight")[
  Let $K <= 2^s - 1$ and label basis states $ket(0), ket(1), dots, ket(K)$ of the clean register. Let $R_k (theta) = exp(theta (ket(k) bra(0) - ket(0) bra(k)))$ be the real Givens rotation and $tilde(R)_k (theta) = exp(i theta (ket(k) bra(0) + ket(0) bra(k)))$ the imaginary one in the plane $(0, k)$, and set
  $ ket(phi(x, y)) = tilde(R)_K (y_K) R_K (x_K) dots.c tilde(R)_1 (y_1) R_1 (x_1) ket(0), quad Pi = I - ket(0) bra(0). $
  Then $F(x, y) = 1 - product_(k=1)^K (cos^2 x_k cos^2 y_k + sin^2 x_k sin^2 y_k)$ and $H_F (0) = 2 I_(2K)$. With only real rotations, $F(x) = 1 - product_k cos^2 x_k$ and $H_F (0) = 2 I_K$. Any family satisfying @eq:exact-rest that reproduces this $2K$-parameter family therefore needs $2^s - 1 >= K$, whatever $c$ is; at $K = 2^s - 1$ the bound of Proposition 4 is attained.
]

#proof[
  The rotations in plane $(0, k)$ act only on $ket(0)$ and $ket(k)$, and the amplitude on $ket(k)$ is zero before step $k$. If the amplitude on $ket(0)$ is $alpha$ before step $k$, then after $R_k (x_k)$ it is $alpha cos x_k$ (with $alpha sin x_k$ on $ket(k)$), and after $tilde(R)_k (y_k)$ it is $alpha (cos x_k cos y_k + i sin x_k sin y_k)$. Multiplying the squared moduli gives $F$, and $cos^2 x cos^2 y + sin^2 x sin^2 y = 1 - x^2 - y^2 + O(|(x, y)|^4)$.
]

#remark(title: "Scope")[
  Proposition 4 says that the clean register must be able to hold the output state. It gives no lower bound for Boolean functions (Corollary 2 evaluates OR trees at $s = 1$, where Boolean outputs are basis states and no continuous family is involved), and none for the clean ancilla count $a$ in Conjecture 1, since $s >= n$ already. In Lean (`CatalyticMonogamy.lean`), `sum_sq_hessian_eq_two_gram` formalizes the formal-jet identity $H_F (0) = 2 J^T J$ over any commutative ring, `exists_nonzero_kernel_ordered_ring` + `no_r_by_m_pos_diag_gram_ordered_ring` prove the fraction-free Bareiss kernel and Gram rank bound constructively over any linearly ordered commutative ring, and `projective_hessian_rank_bound_pos_clean` pairs that threshold at every $s >= 1$ ($dim_RR CC P^(2^s - 1) = 2(2^s - 1)$) with the matching identity-Gram realization `exists_r_by_m_identity_gram` ($J^T J = I_m$ for $m <= 2(2^s - 1)$).
]

= Uniform Oracle Separations <sec:oracle>

== Oracle model and the uniform conjecture

Let $N = 2^m$. For $x in {-1, 1}^N$ we use Shao's controlled phase oracle @Shao26[eq. (2.1)]
$ O_x = ket(0) bra(0) tensor I + ket(1) bra(1) tensor sum_(i=0)^(N-1) x_i ket(i) bra(i), $
acting on one control wire and $m$ address wires, and we extend it to $z in [-1, 1]^N$ by the same formula. Then $norm(O(z))_"op" <= 1$ and $partial O(z) \/ partial z_i = P_i := ket(1) bra(1) tensor ket(i) bra(i)$. For 2-Forrelation the input is a pair $(f, g) in {-1,1}^N times {-1,1}^N$, accessed through the two oracles $O_f$ and $O_g$. Circuits use gates from a fixed finite universal set $cal(G)$ of bounded fan-in, together with oracle gates on $m + 1$ wires of unit cost; the oracle gates are the only wide gates. The controlled form matters: with the uncontrolled oracle $"diag"(x_i)$, $O_(-x) = -O_x$ is a global phase, every algorithm accepts $(f, g)$ and $(-f, g)$ with the same probability, and since $Phi(-f, g) = -Phi(f, g)$ the YES and NO cases of the promise below cannot be told apart. (On how the type of oracle access changes query complexity, see @ABDN26.)

For $f, g in {-1,1}^N$ let $Phi(f, g) = N^(-1) f^T H^(tensor m) g$ with normalized $H$. Following @GRZ21 and @Shao26[§5], fix $epsilon = 1 \/ (60 ln N)$ and the promise
$ "YES": Phi(f, g) >= epsilon\/2, quad quad "NO": Phi(f, g) <= epsilon\/4, $ <eq:grz>
and let $cal(D)_m subset {-1,1}^(2N)$ be the set of pairs satisfying @eq:grz. Write $"Forr"(f, g) = 1$ on YES and $0$ on NO.

#definition(title: "Oracle families and their implementations")[
  Let $cal(D) subset.eq {-1, 1}^M$ be a set of oracle inputs—either the full cube ${-1, 1}^M$ (_total_) or a promise subset—and ${U_O}_(O in cal(D))$ a family of $n$-qubit unitaries.
  + A _clean_ oracle circuit $A^((dot))$ with $a$ clean ancillas $delta$-implements the family if for every $O in cal(D)$ and every $ket(psi)$, $norm(A^O (ket(psi) ket(0^a)) - (U_O ket(psi)) ket(0^a)) <= delta$.
  + A _catalytic_ oracle circuit $B^((dot))$ on the $n$ input qubits and $c$ catalytic qubits, with no clean ancillas, $delta$-implements the family if for every $O in cal(D)$ there is a phase $theta_O$ with $norm(B^O - e^(i theta_O) U_O tensor I_(2^c))_"op" <= delta$.
]

#definition(title: "Uniform relativized approximate space collapse")[
  For a function $delta$ and a constant $delta'$, _URASC$(delta, delta')$_ is the statement: there is a polynomial $q$ such that, for every set $cal(D)$ and every family ${U_O}_(O in cal(D))$ that has a clean oracle circuit of size $T_0$ which $delta(T_0)$-implements it, there is a catalytic oracle circuit of size $q(T_0)$, of any depth and with any number of catalytic qubits, which $delta'$-implements it.
]

This weakens Conjecture 1 in three directions (no depth bound, approximate conclusion, unbounded catalytic space) and strengthens it in one: a single catalytic circuit must work for all oracles in $cal(D)$. Some uniformity is necessary for an oracle statement to say anything. For each _fixed_ oracle $O in cal(D)$, our target $U_O$ is $I$ or $Z$, and both have trivial catalytic implementations with no queries at all. Conjecture 1 quantifies over unitaries, one at a time, so it is not refuted by an oracle family; see @sec:gap.

== The sensitivity bound for catalytic machines

Fix a circuit $B$ on $s$ clean and $c$ catalytic qubits ($s + c >= m + 1$) with $T$ oracle gates, each $O_f$ or $O_g$ on any $m + 1$ wires, followed by a two-outcome measurement ${M, I - M}$. Let
$ rho_0 = ket(0^s) bra(0^s) tensor I_(2^c) \/ 2^c, quad q(z) = "Tr"(M U(z) rho_0 U(z)^dagger), quad U(z) = V_T O(z) V_(T-1) dots.c V_1 O(z) V_0, $
where each $O(z)$ is $O_f$ or $O_g$ evaluated at the corresponding half of $z in [-1, 1]^(2N)$.

#lemma(title: "Trace polynomial")[
  $q$ is a real polynomial of degree at most $2T$ in $z$; it is in general not multilinear (a coordinate can occur on both sides of $rho_0$ and in several queries). For every coordinate $i$ and every $z in [-1, 1]^(2N)$,
  $ |partial q \/ partial z_i (z)| <= 2 T dot norm(P_i)_1 dot norm(rho_0)_"op" <= 2 T dot 2^(s+c-m) dot 2^(-c) = (2 T dot 2^s) / N. $
]

#proof[
  By the product rule, $partial q \/ partial z_i$ is a sum of at most $2T$ terms, one for each occurrence of $O(z)$ in $U(z)$ or $U(z)^dagger$, in which that occurrence is replaced by $P_i$ (tensored with the identity on the other $s + c - m - 1$ wires). By cyclicity each term is $"Tr"(P_i Y)$ where $Y$ is a product of unitaries, contractions $O(z)$, $M$, and one copy of $rho_0$, so $norm(Y)_"op" <= norm(rho_0)_"op" = 2^(-c)$. Hölder's inequality gives $|"Tr"(P_i Y)| <= norm(P_i)_1 norm(Y)_"op"$, and $norm(P_i)_1 = 2^(s+c-m-1) <= 2^(s+c-m)$. The $2^c$ cancels. (Keeping the factor $1\/2$ from the control projector improves every constant below by $2$.)
]

#lemma(title: "Multilinearization")[
  Let $p$ be the multilinear polynomial with $p = q$ on ${-1, 1}^(2N)$. Then $deg p <= 2T$, and for every $i$ and every $x in {-1, 1}^(2N)$ the Boolean derivative satisfies
  $ partial_i p(x) := (p(x^(i <- +1)) - p(x^(i <- -1))) / 2 = 1/2 integral_(-1)^1 (partial q) / (partial z_i) (x^(i <- t)) dif t, quad "so" quad |partial_i p(x)| <= (2 T dot 2^s) / N. $
  The bound holds for every restriction of $p$ (fixing some coordinates to $plus.minus 1$), and on all of $[-1, 1]^(2N)$, since $partial_i p$ is multilinear and its value at an interior point is an average of its values on the cube.
]

#proof[
  Reducing $z_i^2 |-> 1$ does not increase degree. The middle identity is the fundamental theorem of calculus along the edge from $x^(i <- -1)$ to $x^(i <- +1)$, which has length $2$; apply Lemma 8 at each point of the edge.
]

#theorem(title: [Shao's bound in DQC#sub[$s$] form, for catalytic machines])[
  Suppose that for every computational-basis catalyst state $ket(tau)$, $B$ accepts every YES input with probability at least $2\/3$ and every NO input with probability at most $1\/3$. (Restoration of the catalyst is not needed.) Then the acceptance probability $p$ of $B$ started in $rho_0$ is a multilinear polynomial on ${-1,1}^(2N)$ with $deg p <= 2T$, $0 <= p <= 1$, $p >= 2\/3$ on YES, $p <= 1\/3$ on NO, and $max_i norm(partial_i p_rho)_oo <= 2 T dot 2^s \/ N$ for every restriction $rho$.
]

#proof[
  $rho_0$ is the uniform average of $ket(0^s) bra(0^s) tensor ket(tau) bra(tau)$ over basis states $tau$, so acceptance on $rho_0$ is the average of the acceptance probabilities, and the promise gap survives. The rest is Lemmas 8 and 9.
]

This is Shao's Theorem 2.4 @Shao26 in the form of his Remark 2.2 (factor $2^s$ for $s$ clean qubits), stated on the acceptance-probability scale; Shao's output bias is $2p - 1$ (up to sign), whose derivatives are twice ours. His model already lets the oracle act on maximally mixed wires.

#corollary(title: [$"OR"_N$])[
  For a single controlled oracle $O_x$, $x in {-1,1}^N$, let $"OR"_N (x) = 1$ iff some $x_i = -1$. A catalytic algorithm as in Theorem 10 deciding $"OR"_N$ satisfies $N <= 12 T dot 2^s$.
]

#proof[
  At $x = bold(1)$ we have $p(bold(1)) <= 1\/3$ and $p(bold(1)^(i <- -1)) >= 2\/3$, so $|partial_i p(bold(1))| >= (2\/3 - 1\/3)\/2 = 1\/6$. Lemma 9 (with one oracle of $N$ coordinates) gives $1\/6 <= 2 T dot 2^s \/ N$.
]

#corollary(title: "2-Forrelation")[
  A catalytic algorithm as in Theorem 10 deciding the promise @eq:grz satisfies $T^2 dot 2^s = Omega(sqrt(N)) = Omega(2^(m\/2))$, i.e. $T = Omega(2^((m - 2s)\/4))$.
]

#proof[
  Let $tilde(p) = 1 - 2p$, so $tilde(p) in [-1, 1]$, $tilde(p) >= 1\/3$ on NO and $tilde(p) <= -1\/3$ on YES, $deg tilde(p) <= 2T$, and $norm(partial_i tilde(p)_rho)_oo <= 4 T dot 2^s \/ N =: sigma$ for every restriction $rho$ and every $i in [2N]$. Following @Shao26[Prop. 5.3]: for every restriction, $2 L_(1,2)(tilde(p)_rho) = sum_i L_(1,1)(partial_i tilde(p)_rho) <= sum_i (2T - 1) norm(partial_i tilde(p)_rho)_oo <= 2N (2T - 1) sigma$, using @Shao26[Lemma 5.2] ($L_(1,1)(q) <= deg(q) norm(q)_oo$). Hence $L_(1,2)(tilde(p)_rho) <= 8 T^2 dot 2^s$ for _every_ restriction $rho$. This uniformity is what the reduction needs, and it holds because Lemma 9 bounds each coordinate derivative in sup-norm over the whole cube, not just their sum at one point. The Fourier-growth reduction of Girish, Raz and Zhan @GRZ21[Thm. 3.1], as specialized in @Shao26[proof of Thm. 5.6], gives $|EE_U tilde(p) - EE_G tilde(p)| <= O(T^2 dot 2^s \/ sqrt(N)) + o(N^(-1\/2))$, where $U$ is uniform on ${-1,1}^(2N)$ and $G$ is the rounded Forrelation distribution @GRZ21[Def. 2.10]. By @GRZ21[Lemma 2.11], $U$ lies in NO and $G$ in YES with probability $1 - O(N^(-6))$, so the left side is at least $2\/3 - O(N^(-6))$.
]

The two corollaries are consistent with the clean baselines: Grover gives $T = O(sqrt(N))$ for $"OR"_N$ with $s = m + O(1)$, and the bound $N <= 12 T 2^s$ is then slack, as it must be.

== Two-rung separation: exact total Dictator and approximate 2-Forrelation

We establish the failure of uniform relativized space collapse at two complementary rungs. The first rung uses a _total_ Boolean function and an _exact_ ($delta = 0$) single-query clean circuit, eliminating both the promise and exactness hypotheses at once; the second rung moves into the sublinear-query-length regime $m << sqrt(t log t)$ where classical address storage is free.

#theorem(title: [Rung 1: uniform relativized exact total space collapse fails — Dictator])[
  Let $N = 2^m$ and consider the _total_ Dictator family $U_x = Z^((1 - x_0)\/2)$ for _all_ $x in {-1, 1}^N$ on $n = 1$ input qubit.
  + _(Exact clean upper bound, $delta = 0$.)_ Preparing $a = m$ clean ancillas in $ket(0^m)$ and applying a single controlled-$O_x$ gate (with the input qubit on the oracle's control wire and the $m$ clean ancillas on its address register, so $O_x (ket(b) ket(0^m)) = x_0^b ket(b) ket(0^m)$) $0$-implements ${U_x}_(x in {-1, 1}^N)$ on _every_ $x in {-1, 1}^N$ with $T_0 = 1$ query, $0$ non-oracle gates, depth $1$, and $a = m$ clean ancillas returned _exactly_ to $ket(0^m)$ (`ctrlDiag_clean_zero_exact`).
  + _(Catalytic lower bound.)_ Every catalytic oracle circuit using $s$ clean qubits in total (the input qubit plus $s - 1$ clean ancillas) and any number $c$ of catalytic qubits that $1\/6$-implements ${U_x}_(x in {-1, 1}^N)$ makes $T$ queries satisfying
    $ N <= 12 T dot 2^s, quad "i.e." quad T >= 2^(m - s) / 12 = 2^(Omega(a)) "at" s = O(1) $
    (`dictator_sensitivity_tradeoff`).
  Hence URASC$(0, 1\/6)$ is false already on _total_ oracle families—even if the catalytic size budget is relaxed from $"poly"(T_0)$ to $"poly"(T_0 + a) = "poly"(m)$.
]

#proof[
  (1) On computational basis states $ket(b) ket(0^m)$ ($b in {0, 1}$), $O_x (ket(0) ket(0^m)) = ket(0) ket(0^m)$ and $O_x (ket(1) ket(0^m)) = x_0 ket(1) ket(0^m) = (-1)^((1 - x_0)\/2) ket(1) ket(0^m)$, so by linearity $O_x (ket(psi) ket(0^m)) = (Z^((1 - x_0)\/2) ket(psi)) ket(0^m)$ identically for every $x in {-1, 1}^N$. (2) Given a $1\/6$-implementing catalytic circuit $B$, run the Hadamard test on the input qubit ($H$, $B^(O_x)$, $H$, measure in the computational basis and output $1$ on outcome $1$) on any basis catalyst $ket(tau)$. As $(1 - 1\/6)^2 = 25\/36 > 2\/3$, Theorem 10 produces a multilinear polynomial $p$ on ${-1, 1}^N$ with $p(bold(1)) <= 1\/3$ and $p(bold(1)^(0 <- -1)) >= 2\/3$, so $|partial_0 p(bold(1))| >= 1\/6$. Lemma 9 along the single Hamming-$1$ edge flipping $x_0$ gives $1\/6 <= 2 T dot 2^s \/ N$.
]

Note the polarity of Shao's total-function theorem @Shao26[Cor. 2.10], which proves $Q_epsilon^("DQC"_1)(f) >= (1 - 2 epsilon) N$ for _every_ nonconstant total Boolean function $f$: that linear-$N$ bound constrains _catalytic_ circuits from below, not clean circuits, and Rung 1 exploits it directly. At the same time, Rung 1 makes plain _why_ a second rung is essential. In Theorem 13, $T_0 = 1 < m$ (wide oracle address), and the catalytic bottleneck is _address dilution_: when $m - s$ of the oracle's $m$ address wires must be supplied by the unknown catalyst (maximally mixed in DQC#sub[$s$]), each query probes coordinate $0^m$ with weight only $2^(s - m)$. A classical machine with $m$ clean address bits solves $"Dictator"_0$ trivially in $1$ query by writing $0^m$. To separate clean ancillas from catalysis inside the regime where $m$-bit addresses are classically free—specifically, inside Williams's length-restricted relativizing regime $m <= sqrt(t log t)$ @Wil25[Thm. 5.1], with circuit size $T_0 >> m$—we turn to 2-Forrelation.

#proposition(title: "Clean circuits for the Forrelation phase")[
  + _(Hadamard test.)_ Prepare a control qubit in $ket(+)$ and $m$ wires in $ket(+^m)$; apply controlled-$O_g$, controlled-$H^(tensor m)$, controlled-$O_f$ (one query to each oracle; the oracles' own control wire is the test's control); apply $H$ to the control and accept on outcome $0$. The acceptance probability is $(1 + Phi(f, g))\/2$, using $m + 1$ qubits and $O(m)$ gates.
  + _(Amplified phase.)_ Run $k = Theta(m^4)$ copies of (1) coherently in parallel, compute the threshold bit $t = [sum_j b_j > k(1\/2 + 3 epsilon\/16)]$ of the $k$ control outcomes into a fresh qubit with a carry-save adder tree, apply $"CZ"$ between $t$ and the input qubit, and uncompute everything @Ben89. This is a clean oracle circuit on $n = 1$ input qubit with $a = Theta(m^5)$ clean ancillas, size $T_0 = Theta(m^5)$, $2k = Theta(m^4)$ queries and depth $O(log m)$ that $2^(-m^2\/2 + 1)$-implements ${Z^("Forr"(f,g))}_((f,g) in cal(D)_m)$.
]

#proof[
  (1) The test estimates $"Re" bra(+^m) O_f H^(tensor m) O_g ket(+^m) = N^(-1) f^T H^(tensor m) g = Phi(f, g)$. (2) Per copy, acceptance is at least $1\/2 + epsilon\/4$ on YES and at most $1\/2 + epsilon\/8$ on NO; the threshold sits $epsilon\/16$ from both. Hoeffding bounds the probability $delta_0$ that $t != "Forr"$ by $exp(-2k (epsilon\/16)^2) = exp(-k epsilon^2 \/ 128)$, which is at most $2^(-m^2)$ once $k >= 128 ln 2 dot m^2 \/ epsilon^2 = Theta(m^4)$, because $epsilon = 1\/(60 m ln 2) = Theta(1\/m)$. Write the state after computing the copies and $t$ as $ket(Gamma) + ket(Beta)$, where $ket(Beta)$, the component with $t != "Forr"$, has $norm(ket(Beta))^2 <= delta_0$. After the controlled phase the output differs from $(Z^("Forr") ket(psi)) (ket(Gamma) + ket(Beta))$ by at most $norm(Z - I) norm(ket(Beta)) <= 2 sqrt(delta_0)$, and uncomputation maps the latter to $(Z^("Forr") ket(psi)) ket(0^a)$. Sizes: $k$ copies of $O(m)$ gates and $m + 1$ qubits, plus $O(k)$ adders and ancillas; doubling for uncomputation. Depth: the controlled $H^(tensor m)$ fans its control out through a CNOT tree of depth $O(log m)$, the oracle layers have depth $1$, and the adder tree has depth $O(log k) = O(log m)$.
]

#theorem(title: [Rung 2: sublinear-query-length space collapse fails — 2-Forrelation])[
  For every $m$ the family ${Z^("Forr"(f,g))}_((f,g) in cal(D)_m)$ on one qubit has a clean oracle circuit of size $T_0 = Theta(m^5) >> m$, depth $O(log m)$, $Theta(m^5)$ clean ancillas and error $2^(-Omega(m^2))$ (Proposition 14). Every catalytic oracle circuit that $1\/6$-implements it, with any number $c$ of catalytic qubits, makes
  $ T = Omega(2^(m\/4)) = 2^(Omega(T_0^(1\/5))) $
  queries. More generally, a circuit using $s$ clean qubits in total (the input qubit together with $s - 1$ clean ancillas) needs $T^2 dot 2^s = Omega(2^(m\/2))$, so polynomial size forces $s >= m\/2 - O(log m)$. Hence URASC$(delta, 1\/6)$ fails in the $T_0 >> m$ regime for $delta(T_0) = 2^(-Omega(T_0^(2\/5)))$ and every larger $delta$.
]

#proof[
  Prepare the input qubit in $ket(+)$ and the catalyst in any basis state $ket(tau)$, run $B^O$, apply $H$ to the input qubit and measure; output $1$ on outcome $1$. Up to the global phase $e^(i theta_O)$, the output state is within $1\/6$ of $Z^("Forr") ket(+)$, giving success probability at least $(1 - 1\/6)^2 = 25\/36 > 2\/3$ for every $tau$. Theorem 10 and Corollary 12 apply.
]

#corollary(title: "Time versus catalytic space")[
  Adopt the circuit model of Buhrman et al. @BFM25[Def. 15], in which $"BQCSPACE"_C [s, c]$ machines are quantum circuits of length $2^(O(s))$, relativized by adding the oracle gates. By the standard diagonalization over input lengths there is an oracle $O$ relative to which the Forrelation promise problem lies in $"BQTIME"[O(m^3)]^O$ ($Theta(m^2)$ sequential Hadamard tests on $m + O(log m)$ qubits) but not in $"BQCSPACE"_C [s, c]^O$ for any $s = o(m)$ and any $c$. In time-space terms, catalytic algorithms of time $"poly"(m)$ need $s >= m\/2 - O(log m)$ clean qubits, whatever $c$ is.
]

#proof[
  With $s = o(m)$ the circuit length is $T <= 2^(O(s)) = 2^(o(m))$, so $T^2 2^s = 2^(o(m))$, contradicting Corollary 12 for large $m$. The upper bound repeats test (1) of Proposition 14 $Theta(1\/epsilon^2) = Theta(m^2)$ times.
]

#remark(title: "Relation to Williams")[
  Williams' simulation $"TIME"[t] subset.eq "SPACE"[O(sqrt(t log t))]$ is non-relativizing @Wil25[§5], and his Theorem 5.1 relativizes only for oracle queries of length at most $sqrt(t log t)$. Unlike Rung 1 (where $t = O(1) < m$ violates length restriction), Corollary 16 sits _strictly inside_ Williams's relativizing window: with $t = Theta(m^3)$, query length $m = t^(1\/3) << sqrt(t log t)$ makes $m$ classical address bits free inside $O(sqrt(t log t))$ space, while quantum catalytic clean space $s = o(m) = o(t^(1\/3))$ still fails exponentially.
]

== Why Conjecture 1 itself survives <sec:gap>

Taken together, Theorems 13 and 15 narrow the defenses of @FMSS26[Conjecture 1] substantially.

+ _Non-uniformity and white-box access (the primary surviving shield)._ In the wide-oracle regime, Rung 1 (Theorem 13) _already_ meets both exactness ($delta = 0$ ancilla restoration) and totality (${-1, 1}^N$ with no promise), so neither exactness nor promise is what protects Conjecture 1 there. What protects Conjecture 1 is *non-uniformity*: Conjecture 1 quantifies over individual unitaries one at a time, and the compilers of @FMSS26 inspect the explicit gate description of the circuit. For each fixed $x$ (or $(f, g)$), the target unitary $U_O in {I, Z}$ has a trivial $0$-query, $O(1)$-gate implementation; black-box oracle gates hide that gate structure from a uniform compiler.
+ _Totality vs. sublinear query length ($m << sqrt(t log t)$)._ If one restricts attention to the sublinear-query-length regime $T_0 >= m$ (or $m << sqrt(t log t)$) of Rung 2, a total Boolean function on ${-1, 1}^N$ cannot exhibit an exponential $"poly"(m)$ vs. $2^(Omega(m))$ quantum-clean query gap over classical address access @BBCMW01 (on total $"OR"_N$, Grover gives $T_0 = Theta(2^(m\/2))$ against $T dot 2^s = Omega(2^m)$ from Corollary 11, a quadratic gap in $T$), which is why Rung 2 uses a promise domain $cal(D)_m$.
+ _Exactness ($delta = 0$) in the $T_0 = "poly"(m)$ promise regime, and two algebraic traps._ Majority amplification in Proposition 14 leaves ancilla garbage of amplitude $2^(-Omega(m^2))$. Pursuing $delta = 0$ in $"poly"(m)$ gates over ${H, T, "CNOT"}$ (`PvPCore/ExactSpaceCollapse.lean`) uncovers two instructive traps:
  - _Parseval Hamming-distance trap_: for naive unsigned bent Forrelation ($g = plus.minus hat(f)$ with $f$ bent, $Phi(f, g) = plus.minus 1$), Parseval's identity $chevron.l hat(f), hat(f)' chevron.r = chevron.l f, f' chevron.r$ places every YES pair $(f, +hat(f))$ and NO pair $(f', -hat(f)')$ at exact Hamming distance $(N - chevron.l f, f' chevron.r)\/2 + (N + chevron.l hat(f), hat(f)' chevron.r)\/2 = N$ in ${-1, 1}^(2N)$, so symmetric Hamming-layer bounds @Shao26[Thm. 2.9] yield only $T dot 2^s = Omega(1)$.
  - _4-query DQC#sub[1] self-duality trap on signed bent shifts_: for _signed bent-shift_ pairs $(tau F, sigma hat(F))$ versus $(tau F, sigma (-1)^(t dot (-)) hat(F))$ ($t != 0^m$, $tau, sigma in {-1, 1}$), Wiener–Khinchin forces $Phi = 0$ on NO (`bent_shift_forrelation_zero`), autocorrelation slices satisfy $sum_x (-1)^(w dot x) f(x xor z) f(x) = 0$ whenever $z dot w = 1$ (`bent_deriv_walsh_vanishes_off_hyperplane`), and $(I tensor W^dagger) C_(ket(0^m))(Z) (I tensor W)$ cancels $(plus.minus 1)^2 = +1$ with $delta = 0$ in $4$ queries (`cleanConjZ4_exact_phase_cancel`). However, for $V_(f, g_s) = W D_(g_s) W D_f W$, trace cyclicity and flat Hadamard magnitudes give $2^(-m) "Tr"(V_(f, g_s)^2) = (EE_x [f(x) g_s (x)])^2$ (`dqc1_four_query_self_dual_trace`), which on _unmasked self-dual_ seeds ($hat(f) = plus.minus f$) equals $1$ on YES ($s = 0^m$) and $0$ on NO ($s != 0^m$) (`dqc1_self_dual_bent_shift_leak`)—allowing a $4$-query DQC#sub[1] circuit with _zero_ clean ancillas to break unmasked seeds. Contragredient masking $(x, y) |-> (A x, A^(-T) y)$ over $A in "GL"(m, FF_2)$ preserves $Phi$ while suppressing $(EE_x [f(A x) hat(f)(A^(-T) x)])^2$ to $O(2^(-m))$, matching all Walsh–Fourier moments of degree $<= 3$ and isolating level-$4$ Fourier growth $L_(1,4)(p) = o(N)$ at $Delta_4 = (2^(m-1) - 1)^(-1) = Theta(1\/N)$ as the exact analytic bottleneck. (Similarly, _plateaued_ pairs with $Phi(f, g) in {0, plus.minus 1\/2}$ achieve $delta = 0$ in $12$ queries via one Chebyshev-$T_3$ step $Q = -W R_0 W^dagger R_0 W$, `chebyshev_T3_exact_amplification_yes`.)

#proposition(title: [Quantum logspace in catalytic logspace: $"PromiseBQL" subset.eq "PromiseCLP"$])[
  Every promise problem in bounded-error quantum logspace lies in polynomial-time catalytic logspace ($"PromiseBQL" subset.eq "PromiseCLP"$); in fact, for $s(n) = O(log n)$ qubits ($D = 2^(s(n)) = "poly"(n)$) and $T(n) = "poly"(n)$ gates, simulation uses $O(log n)$ clean workspace, $"poly"(n)$ time, and near-linear catalytic space $O(T D log^2(T D))$ via single integer determinant minors @CDS26[Cor. 5.1.1] (or $O(D log D log T)$ via layered branching-program evaluation @CDS26[Thm. 3.4]).
]

#proof[
  Fix $Pi = (Pi_"yes", Pi_"no") in "PromiseBQL"$. By Fefferman and Remscrim @FR21 (space-bounded deferred measurement together with $O(log n)$-space Solovay–Kitaev gate compilation and the standard 1-qubit realification $a + b i |-> mat(a, -b; b, a)$), $Pi$ is decided with acceptance gap $[0, 1\/3] union [2\/3, 1]$ by a deterministic-logspace-uniform family ${C_x}$ of unitary circuits over the real universal gate set ${"Toffoli", H}$ on $s = O(log n)$ qubits ($D = 2^s = "poly"(n)$) of length $T = "poly"(n)$, acting on $ket(0^s)$ and measuring wire $0$ in the computational basis (`PvPCore/Syntax.lean`, `evalCircuitMat_orthogonal`).

  Bypassing analytic matrix-inversion conditioning @TaS13, lift each gate $G_t$ ($0 <= t < T$) to exact integers: $2 G_t = A_t + B_t sqrt(2)$ with $A_t, B_t in {-2, -1, 0, 1, 2}^(D times D)$ (`twiceGate_eval`). Under the ring homomorphism $iota(A + B sqrt(2)) = mat(A, 2 B; B, A) in ZZ^(2D times 2D)$ (`zsqrt2Block_mul`), the circuit unitary $U_x = G_(T-1) dots.c G_0$ satisfies $iota(2^T U_x) = mat(A_"tot", 2 B_"tot"; B_"tot", A_"tot") = iota(2 G_(T-1)) dots.c iota(2 G_0)$ (`circuitZSqrt2Blocks_iteratedProd`). Because each gate in ${"Toffoli", H}$ has either $B_t = 0$ or $A_t = 0$, at every depth either $B_"tot" = 0$ or $A_"tot" = 0$, so $4^T |(U_x ket(0^s))_y|^2 = (A_"tot")_(y, 0)^2 + 2 (B_"tot")_(y, 0)^2 in ZZ_(>= 0)$ for every $y in {0, 1}^s$ (`evalCircuitMat_4pow_sq_eq_zsqrt2`; cf. the Fortnow–Rogers integer path-gap factorization $(sqrt(2))^h (U_x)_(y, 0) in ZZ$, `evalCircuitMat_eq_scaled_intPathGap`). Thus $p_"acc" (x) = S_"acc" (x) \/ 4^T$ for the exact integer $S_"acc" (x) := sum_(y : y_0 = 1) ((A_"tot")_(y, 0)^2 + 2 (B_"tot")_(y, 0)^2) in [0, 4^T]$, and the Born promise thresholds $p_"acc" (x) >= 2\/3$ versus $p_"acc" (x) <= 1\/3$ are equivalent to $3 S_"acc" (x) >= 2 dot 4^T$ versus $3 S_"acc" (x) <= 4^T$ (`bql_circuit_accept_numerator_eq_cramer_minor_sum_sq`, `bql_accept_promise_iff_numerator`).

  Assemble the $N times N$ ($N = (T + 1) dot 2 D = "poly"(n)$) block lower-bidiagonal matrix $L_x$ with $I_(2D)$ on diagonal blocks $(t, t)$ and $-iota(2 G_t)$ on subdiagonal blocks $(t + 1, t)$, whose entries lie in ${-2, -1, 0, 1, 2}$ and are logspace-computable from $(x, r, c)$. Since $L_x$ is unit lower-triangular, $det(L_x) = 1$ (`bidiag_det_eq_one`), and its explicit block lower-triangular inverse has bottom-left $(T, 0)$ block $iota(2^T U_x)$ (`bidiag_mul_lowerInverse_eq_id`). By Cramer's rule (`matMul_adjugate_right`, `bidiag_cramer_iterated_prod`, `bql_circuit_cramer_minor`), $(A_"tot")_(y, 0)$ and $(B_"tot")_(y, 0)$ equal, up to explicit $plus.minus 1$ signs, single $(N - 1) times (N - 1)$ integer minors of $L_x$ obtained by erasing row $(0, 0)$ and column $(T, y)$ (resp. $(T, D + y)$); `PvPBridge/FrontierAssuranceBridge.lean` (`pvPCoreMatDet_eq_mathlibDet`, `bql_circuit_cramer_minor_mathlibDet`) welds `PvPCore.matDet` identically to Mathlib4's `Matrix.det`, certifying both entries as signed cofactor determinants of the unimodular integer matrix $L_x$.

  To decide $2 S_"acc" (x) > 4^T$ (which separates $p_"acc" (x) >= 2\/3$ from $p_"acc" (x) <= 1\/3$) in $O(log n)$ clean workspace, enumerate by trial division the first $K = 2 T + 2$ odd primes $p_1 < dots.c < p_K$ ($p_r = O(T log T)$, each $O(log n)$ bits), so $product_(r=1)^K p_r > 2 dot 4^T >= 2 S_"acc" (x) >= 0$. In `PvPCore/Syntax.lean`, `bql_catalytic_mod_det_decides_promise` verifies the end-to-end catalytic modular-determinant loop against any `CatalyticModDetSubroutine` and `CRTReconstruction` contract (inhabited constructively for any pairwise-coprime modulus list by `CRTReconstruction.search`), proving that threading the catalyst through the residue accumulation `catResidueLoop` restores the catalyst identically (`RealizesCatalytic.seq`) and separates $p_"acc" (x) >= 2\/3$ from $p_"acc" (x) <= 1\/3$ via $[2 S_"acc" (x) > 4^T]$. Three external complexity-class theorems supply the uniform space/time instantiations around this mechanized algebraic core: Fefferman–Remscrim @FR21 (logspace deferred measurement and real gate compilation into ${"Toffoli", H}$), Chakraborty–Datta–Shandilya @CDS26[Cor. 5.1.1, Thm. 3.4] (evaluating each modular determinant in $"CTISP"["poly"(N), O(log N), O(N log^2 N)]$ or $iota(2^T U_x) mod p_r$ directly in catalytic space $O(D log D log T)$ to instantiate `CatalyticModDetSubroutine`), and Hesse–Allender–Barrington @HAB02 (replacing the witness search `CRTReconstruction.search` with a $"DLOGTIME"$-uniform $"TC"^0 subset.eq "L"$ Chinese-remainder comparator). Composing the outer $O(log n)$-space, $"poly"(n)$-time @HAB02 comparator with on-demand calls to the $"poly"(n)$-time @CDS26 catalytic residue subroutine (single-layer transducer composition, total time $"poly"(n) dot "poly"(n) = "poly"(n)$) decides $Pi$ in $"PromiseCLP"$.
]

= Mechanized Verification Scope (`lean/PvPCore` and `lean-bridge/PvPBridge`)

The companion Lean 4.36.0 development is organized into two layers plus a cross-language parity suite:
- *Layer 1 (`lean/PvPCore`, zero external dependencies):* A constructive kernel compiled with `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `100%` free of `Classical.choice` (every declaration audited via `#print axioms` in `PvPCore/AxiomAudit.lean` depends exclusively on `[propext, Quot.sound]` or zero axioms). It mechanizes the algebraic, combinatorial, hypercube-Fourier, and circuit-semantics cores summarized in Table 2.
- *Layer 2 (`lean-bridge/PvPBridge`) and Lean-to-Rust golden-vector parity:* Connects `PvPCore` directly to `PaperLib`, `CslibFrontier`, and `Mathlib4` (`0` `sorryAx`, `0` `.megatheoremAx`, `0` `Lean.ofReduceBool`, audited in `PvPBridge/BridgeAudit.lean`), including `PvPBridge/FrontierAssuranceBridge.lean` (`pvPCoreMatDet_eq_mathlibDet`, `bql_circuit_cramer_minor_mathlibDet`, `DyadicQ` $arrow.r.hook$ $RR$, and `ComplexPair DyadicQ` $arrow.r.hook$ $CC$), `PvPBridge/DyadicCrtBQL.lean`, `PvPBridge/CatalyticQuantumBridge.lean`, and `PvPBridge/BentDesignBridge.lean`. Across the Lean/Rust boundary, `PvPCore/GoldenVectorAssurance.lean` and `rust/tests/test_lean_golden_vectors.rs` verify bit-exact agreement across seven algebraic and simulation subsystems.
- *External analytical and complexity-class hypotheses:* The continuous matrix Hölder / operator-norm derivative bound of Lemma 8 and the analytic rounded-Gaussian Fourier-growth tail of @GRZ21[Thm. 3.1] in Corollary 12 remain external analytical hypotheses; in Proposition 17, Fefferman–Remscrim @FR21 (deferred measurement and logspace gate compilation), Chakraborty–Datta–Shandilya @CDS26 (catalytic logspace modular determinant evaluation), and Hesse–Allender–Barrington @HAB02 (`TC^0 subset.eq L` CRT thresholding) provide the uniform machine-level wrappers around the mechanized algebraic and CRT-decision core.

#figure({
  set text(size: 8.2pt)
  set par(justify: false)
  table(
    columns: (1.28fr, 2.32fr, 1.15fr),
    inset: 4.8pt,
    align: (left, left, left),
    [*Statement*], [*Lean declarations*], [*Module & axiom profile*],
    [Dyadic $ZZ[1\/sqrt(2)]$ quotient & canonical `sde`], [`DyadicQ.instCommRingOps`\ `Dyadic.equiv_iff_reduce_eq`\ `Dyadic.sde_spec`], [`Dyadic.lean` (`Choice`-free)],
    [Theorem 1 & Corollary 2: two-wire `AND`/`OR` trees + Pauli restoration], [`ch_commutator_s1_c1_and_exact`\ `ch_commutator_s1_c1_restores_all_real_paulis`\ `chAndTree_correct`\ `chOrTree_correct`], [`CatalyticMonogamy.lean` (`Choice`-free)],
    [Proposition 3(2): two classical $S_4$ wires cannot compute catalytic `AND`], [`no_s4_classical_2wire_catalytic_and`\ `classical_2wire_xor`], [`CatalyticMonogamy.lean` (`Choice`-free)],
    [BCKLS trajectory counting core @BCK14], [`bckls_trajectory_injective`\ `bckls_total_visited_states_le`\ `bckls_markov_2S_le`], [`CatalyticMonogamy.lean` (`Choice`-free)],
    [Classical DQC#sub[1] acceptance of permutation circuits], [`dqc1AcceptRaw_permMatProd_eq_card`], [`Catalytic.lean` (`Choice`-free)],
    [Proposition 4: formal Hessian $H = 2 J^T J$, ordered-ring Bareiss Gram bound, & $s >= 1$ tight threshold], [`sum_sq_hessian_eq_two_gram`\ `exists_nonzero_kernel_ordered_ring`\ `no_r_by_m_pos_diag_gram_ordered_ring`\ `exists_r_by_m_identity_gram`\ `projective_hessian_rank_bound_pos_clean`], [`CatalyticMonogamy.lean` (`Choice`-free)],
    [Lemma 8 trace cancellation, Corollary 11 ($N <= 12 T 2^s$), & Shao Prop. 5.3 Walsh double count], [`catalytic_oracle_trace_cancel`\ `boolean_or_sensitivity_tradeoff`\ `walsh_level2_derivative_double_count`\ `shao_prop53_level2_bound`], [`SensitivityBounds.lean` (`Choice`-free; Bernstein/Hölder assumed)],
    [Theorem 13 (Rung 1 exact total Dictator) & §4.4 Chebyshev-$T_3$, bent-shift & 4-query DQC#sub[1] trace], [`ctrlDiag_clean_zero_exact`\ `dictator_sensitivity_tradeoff`\ `chebyshev_T3_exact_amplification_yes`\ `bent_shift_forrelation_zero`\ `bent_deriv_walsh_vanishes_off_hyperplane`\ `dqc1_four_query_self_dual_trace`], [`ExactSpaceCollapse.lean` (`Choice`-free)],
    [GoI minor `sde` monotone, nonzero-loop Redheffer identity & prime birth ($7 |-> 13$)], [`minor_sde_monotone_contractWire0`\ `det_redheffer_nonzero_loop_identity`\ `redheffer_common_denom_bound`\ `pythagorean_345_sde_zero_yet_non_perm`\ `redheffer_prime_birth_7_to_13`], [`PositivMonotone.lean` (`Choice`-free)],
    [Proposition 17: $"PromiseBQL" subset.eq "PromiseCLP"$ Cramer-minor numerator, promise iff, CRT search, & catalytic mod-det loop], [`evalCircuitMat_orthogonal`\ `RealizesCatalytic.seq`\ `bql_circuit_cramer_minor`\ `bql_circuit_accept_numerator_eq_cramer_minor_sum_sq`\ `bql_accept_promise_iff_numerator`\ `CRTReconstruction.search`\ `bql_catalytic_mod_det_decides_promise`], [`Syntax.lean` (`Choice`-free)],
    [Cross-library `Mathlib4` determinant weld, ring embeddings, & 7-subsystem Rust golden vectors], [`pvPCoreMatDet_eq_mathlibDet`\ `bql_circuit_cramer_minor_mathlibDet`\ `dyadicQToReal`\ `complexPairDyadicToComplex`], [`PvPBridge/FrontierAssuranceBridge.lean` + `GoldenVectorAssurance.lean`],
  )
},
  caption: [What the Lean development checks.],
)

#bibliography("refs.bib", title: "References", style: "association-for-computing-machinery")
