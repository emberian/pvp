#set document(
  title: "Thermodynamic Catalytic Inversion, Dephasing Liberation, and the (3+1)D Reflective Instantiation Fixed Point",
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

#align(center)[
  #text(size: 15.0pt, weight: "bold")[
    Thermodynamic Catalytic Inversion, Dephasing Liberation,\
    and the $(3 + 1)$D Reflective Instantiation Fixed Point
  ]
  #v(0.55em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.2em)
  #text(size: 9.3pt, fill: luma(90))[December 2026 · companion Lean 4 & Rust developments: `lean/PvPCore` (`Classical.choice`-free), `rust/`]
]

#v(0.65em)

#block(
  inset: (x: 16pt, y: 9.5pt),
  fill: luma(246),
  radius: 3pt,
)[
  *Abstract.* Asymptotic circuit complexity treats $(CC^2)^(tensor n)$ and ${0, 1}^n$ symmetrically, quotienting out spatial dimension $d$, positive baryonic rest mass $m_B > 0$, local Gauss-law constraints, and finite-temperature Landauer dissipation. Once embedded in a radius-$R$ ball $B_R subset.eq RR^d$ at positive ambient temperature, classical and quantum catalytic resources undergo a structural inversion inside the dimensional window $d in {2, 3}$. We establish six groups of theorems—mechanized from first principles in Lean 4 (free of `Classical.choice`, `0` `sorryAx`) and paired with bit-packed Rust homology, streaming, and Clifford-SMG verifiers—characterizing this inversion and its algebraic consequences for physical computation, emergent gravity, baryogenesis, chiral mirror gapping, and nonlocality:

  + *Local-depolarizing $D_C$-cancellation, 3-rung Gauss rigidity, and the $(3 + 1)$D staircase.* Under 1-qubit depolarizing noise $cal(E)_eta^(tensor (s + c))$ on full complex unitary circuits and arbitrary-trace projectors, Pauli-weight Parseval contraction cancels $D_C = 2^c$ identically, collapsing closed-box noisy $"BQCL"$ depth to $T = O((s + 1)\/eta)$ independently of $c$, while 2D surface cooling caps steady-state quantum negentropy at $O(R^2 \/ eta) < c_"bulk" R^3$. While global $ZZ_2$ product catalysis flips parity and global $U(1)$ marginal catalysis unlocks variance $chevron.l Q_R^2 chevron.r : 0 -> 1$, _local_ graph Gauss's law ($nabla_v dot E = q_v ==> Q_R = Phi_(partial R)$) induces a constructive Kogut–Susskind electric-center factorization on arbitrary finite graphs, locking _all_ moments of $Q_R$ under marginal restoration (with neutral interior-dipole and non-trivial $d_"int" = 8$ closed-plaquette magnetic-loop escapes). Lightcone packing, 2D Landauer cooling, and Schwarzschild hoop bounds induce the conditional scaling staircase $Omega(n^(1\/3) T) < Omega(n^(1\/2) T) < Omega(n T)$ and finite de Sitter ceiling $4 Lambda G^2 m_B^2 n^2 < 3 c^4$.
  + *Homological Poincaré–Peierls duality ($d in {2, 3}$) and the `BDL26` de Sitter audit.* On the $d$-dimensional cubical torus $TT_ell^d$ over $FF_2$ ($partial^2 = 0$, $H_X H_Z^T = 0$), $0$-form Ising spin droplets have exact boundary weight $|delta_0 (D_m)| = 2 d m^(d - 1)$ ($2$ in $d = 1$ vs. $6 m^2$ in $d = 3$), whereas _every_ smooth cubical $(d, k)$ Toric Code in $d in {2, 3}$ admits a non-trivial logical error traversed via energy-$<= 2$ string intermediates, and the 4D $(2, 2)$ Toric Code @DKLP02 achieves $4 m$ membrane tension and girth-$4$ closed-loop meta-checks ($|s| >= 4$). Auditing Balasubramanian, Davydova, and Lin's @BDL26 translation-breaking 3D passive quantum memory shows that one $(R_Z compose R_X)$ doubling at their proven scale $lambda approx 5.4 times 10^(24)$ requires volume factor $(lambda^3)^2 > 10^(148) >> 10^(122)$, exceeding the de Sitter Bekenstein–Hawking horizon.
  + *Dephasing liberation (`BQSkinCL`) and 4-pass `IP`#sub[2] holographic separation.* Thermal $Z$-pinching of a bulk catalyst onto a classical diagonal MASA dissolves coherent $"QCL"$ halting-time rigidity: the embodied hybrid class $"BQSkinCL"$ ($O(log n)$ coherent skin qubits + $"poly"(n)$ dephased classical catalytic bits) satisfies $"CL"^O, "QCL"^O subset.neq "BQSkinCL"^O$ simultaneously. On 4-pass streaming $"IP"_2 (x, y)$ across $partial B_R$ ($R^2 \/ eta << N <= c_"vol" R^3$), 1-clean-bit passive 3D Ising $"CL"$ succeeds with $0$ error and exact restoration, whereas _every_ $S_"q"$-qubit quantum protocol (both unitary with unbounded external EPR entanglement and arbitrary irreversible CPTP channels) satisfies $(1 - 2 epsilon)^2 2^N <= 2^(6 S_"q") + 1$—proved constructively via Gram-PSD Cauchy–Schwarz @NS06 @CvDNT98 and fraction-free Gram–Schmidt, with exponent $6 S_"q"$ matched to within $1$ bit by an explicit $N = 6 S_"q" - 1$ zero-error EPR-superdense protocol.
  + *Weinberg–Witten selection, multipole parity cancellation, and `(-1) + (+1) = 0` reflective closure.* Mechanizing the 5th-degree $45^degree$ Lorentz conjugation annihilator $(cal(L) - cal(I))(cal(L)^2 + cal(I))(cal(L)^2 - sqrt(2) cal(L) + cal(I)) = 0$ of Weinberg–Witten @WW80 proves spin-$1$ Maxwell stress tensors survive ($cal(L)^2 M = -M$) while in-bulk spin-$2$ gravitons and spin-$3\/2$ gravitinos vanish identically. Harmonic diffeomorphism gauge quotients $h = "embedTT"(h_perp) + delta_xi$ yield $0$ propagating gravitons in $d in {1, 2}$ and the exact $2$-dimensional $(+, times)$ basis in $d = 3$. Placing $2^(k - 1)$ positive-mass baryons ($m_B > 0$) on even vs. odd parity vertices of ${0, 1}^k -> RR^3$ cancels _all_ static gravitational multipoles of degree $< k$. Surface cooling ($d -> d - 1$) plus holographic radial RG ($d - 1 -> d$, $"AdS"_4 \/ "CFT"_3$ @ABJM08) closes a dimension-preserving instantiation loop uniquely pinned to $d = 3$ with well-founded Breuer @Bre95 descent $r_"next"^3 <= C R^2 ==> r_"next" < R$.
  + *Baryogenesis locks, `SM15` $->$ `SM16` ($nu_R$) uniqueness, microscopic quartic Symmetric Mass Generation, and the Tsirelson firewall.* Generating net baryons $B > 0$ algebraically requires evading Rung-3 Gauss locking, non-unital Landauer cooling ($S S^dagger = I$ doubly-stochastic cancellation @TTWZ79 kills equilibrium $chevron.l Delta B chevron.r$ even under $B$ and $C P$ violation), two-path quantum loop interference ($-4 "Im"(g_1 overline(g)_2) "Im"(A_1 overline(A)_2)$ @NW79), and completing `SM15` (whose hypercharge ratios $(1, -4, 2, -3, 6)$ are uniquely pinned by Geng–Marshak cubic factorization $-18 y_Q (y_u + 4 y_Q)(y_u - 2 y_Q) = 0$ @GM89 and generated alongside $(B - L)_3$ by $"Spin"(10)$ Cartan weights on $Lambda^"even" (CC^5)$) with the _unique_ sterile Weyl singlet $nu_R^c$ (`(B-L)_3 = +3`, $-27 + 3^3 = 0$). At `16` Weyl modes, real Bott periodicity $"Cl"_(8, 0)(ZZ) tilde.equiv M_16 (RR)$ lifts the BDI Kramers/parity obstructions forcing degeneracy for $N_f in {2, 4, 6}$: the 14-term Fidkowski–Kitaev `[8,4,4]` $"Spin"(7)$ quartic interaction @FK10 ($H_"FK" = I_16 + P_8 - 2 Omega Omega^T$) and its two-octet `16`-mode sum-of-squares lift @WW20 @WY22 open an exact spectral gap $Delta E = 14$ with zero single-Majorana or quadratic bilinear condensates. Finally, Tsirelson's sum-of-squares decomposition $4 I - sqrt(2) C_"CHSH" = S_0^T S_0 + S_1^T S_1 >= 0$ @Tsi80 acts as a holographic firewall against super-quantum no-signaling `PR-boxes` @PR94, which collapse $N$-bit $"IP"_2$ to $1$ bit @vD05 and would shatter the $O(R^2)$ causal boundary.
]

= Embodied Catalytic Matter and the $d = 3$ Fixed Point

Textbook complexity classes start from an empty register $ket(0^s)$. Embodied computational systems—enzymes, cells, brains, and planetary hardware—inhabit condensed matter already packed to density $Theta(R^3)$ with structured state $tau$ that cannot be bulk-erased without violating 2D surface heat rejection ($k_B T ln 2 dot R^3 >> R^2$) and destroying the host itself. _Catalytic computation_ @BCK14 @BFM25 is thus the native operational model of persistent physical matter.

Intersecting five independent mathematical conditions on spatial dimension $d >= 1$—(1) propagating spin-$2$ bulk gravitons ($dim "TT"(d + 1) = ((d + 1)(d - 2))\/2 > 0 ==> d >= 3$), (2) UV-renormalizable Yang–Mills coupling ($[g_"YM"^2] = 3 - d >= 0 ==> d <= 3$), (3) Ehrenfest circular-orbit radial stability @Ehr17 ($r_0^(d + 1) V''_"eff" (r_0) = (4 - d) k > 0 ==> d <= 3$), (4) the Poincaré–Peierls catalytic window ($d in {2, 3}$), and (5) Hadamard tail-free odd-dimension Huygens lightcones ($"Odd"(d) and d >= 3$)—uniquely isolates the singleton $d = 3$ (`PvPCore.wwr_fivefold_d3_singleton`).

= Local Noise $D_C$-Cancellation, 3-Rung Gauss Rigidity, and $(3 + 1)$D Ceilings

#theorem(title: [Local-depolarizing $D_C$-cancellation (complex & arbitrary-projector) and area-law negentropy ceiling])[
  + *Complex & unbalanced-projector closed-box depth collapse (`PvPCore.complex_closed_box_noisy_bqcl_depth_collapse`, `PvPCore.complex_unbalanced_noisy_bqcl_distinguishability_collapse`):* Expand $"Mat"_D ("ComplexPair" R)$ ($D = 2^(s + c)$) in the $4^(s + c)$ Hermitian Pauli strings $P in {I, X, Y, Z}^(tensor (s + c))$ of weight $w(P)$. Under 1-qubit depolarizing noise $cal(E)_eta^(tensor (s + c)) (P) = (1 - eta)^(w(P)) P$ and arbitrary complex unitary layers $U_t^dagger U_t = I_D$, every traceless $Delta$ satisfies $norm(cal(E)_eta^(tensor (s + c)) (Delta))_F^2 <= (1 - eta)^2 norm(Delta)_F^2$. On $rho_0 = rho_S tensor (I_(D_C)\/D_C)$ and _any_ Hermitian projector $P_"acc"$ of arbitrary trace $r = "Tr"(P_"acc")$ ($"Tr"((P_"acc" - (r\/D) I)^2) = r(D - r)\/D <= D\/4$), Frobenius Cauchy–Schwarz cancels $D_C = 2^c$ identically toward the input-independent baseline $mu = r\/D$:
    $ 4 ("Pr"_"acc" (U, T) - r / D)^2 <= (2^s - 1)(1 - eta)^(2 T). $
    By pure-to-mixed convexity across computational-basis catalysts, bounded error $[0, 1\/3] union [2\/3, 1]$ on pure catalysts forces $T < B(s + 4)$ for balanced projectors and $1 <= 18(2^s - 1)(1 - eta)^(2 T)$ ($T = O((s + 1)\/eta)$) for arbitrary unbalanced YES/NO circuit pairs, independently of $c$ (extending `PvPCore.closed_box_noisy_bqcl_depth_collapse`).
  + *Open-box boundary-cooling area law (`PvPCore.boundary_cooling_area_law_sub_volume`):* Under the qubit MLSI contraction $N(cal(E)_eta^(tensor m)(rho)) <= (1 - eta)^2 N(rho)$ @BDR20 with fresh qubit intake $r <= C_"surf" R^2$ across $partial B_R$ @BGM24 @PM25, steady-state negentropy obeys $eta(2 - eta) N_t <= r$, strictly sub-volumetric ($N_t < c_"bulk" R^3$) for $R > C_"surf" \/ (c_"bulk" eta)$.
]

#theorem(title: "Three-rung global versus local Gauss-law catalytic rigidity and exponent staircase")[
  + *Rung 1 (Global $ZZ_2$) & Rung 2 (Global $U(1)$):* Global $ZZ_2$ product catalysis flips $chevron.l Z_R chevron.r : +1 -> -1$ (`PvPCore.rung1_global_z2_product_catalysis_flips_parity`), and global $U(1)$ marginal catalysis locks $chevron.l Q_R chevron.r = 0$ @Abe14 while unlocking variance $chevron.l Q_R^2 chevron.r : 0 -> 1$ @TS22 @WT26 (`PvPCore.rung2_global_u1_marginal_catalysis_unlocks_second_moment`).
  + *Rung 3 (Local Graph Gauss's Law & Constructive CHR Completeness):* On any finite oriented graph $G = (V, E)$ partitioned into $R union.sq overline(R)$, local Gauss's law $nabla_v dot E = q_v$ ($forall v in R$) cancels interior links to give $Q_R = sum_(v in R) q_v = Phi_(partial R)$ (`PvPCore.gauss_law_region_sum_eq_boundary_flux`, with $sum_(v in V) q_v = 0$ on any closed graph, `PvPCore.u1_closed_graph_total_charge_zero`). Partitioning $E = E_"int" union.sq E_"out"$ at any link truncation $[0, M)$ canonically bijects _every_ Gauss-law solution $(q|_R, E)$ onto $M^(|E_"int"|) times M^(|E_"out"|)$ (`PvPCore.kogutSusskind_chr_completeness`), factoring every $f(Q_R) = I_(d_"int") tensor "diag"(f compose Phi_(partial R))$ into the Casini–Huerta–Rosabal exterior electric center @CHR14, locking _all_ moments $chevron.l Q_R^k chevron.r$ and obeying $sum_q |p'(Q_R = q) - p(Q_R = q)| <= sum_x |sigma'_(x, x) - sigma_(x, x)|$ (`PvPCore.rung3_local_gauss_marginal_catalysis_locks_all_moments`). Neutral interior dipoles (`PvPCore.neutral_dipole_and_wilson_loop_preserve_gauss_and_boundary`) and non-trivial $d_"int" = 8, d_"ext" = 4$ interior-plaquette magnetic circulation unitaries (`PvPCore.plaquette_magnetic_loop_escapes_rung3_lock`) escape cleanly.
  + *$(3 + 1)$D scaling staircase & de Sitter ceiling:* Under externally supplied 3D packing ($n T^3 <= kappa_3 c^3 T_"phys"^3$), 2D Landauer cooling ($epsilon_L n T^2 <= phi_"max" c^2 T_"phys"^2$), and Schwarzschild hoop ($2 G m_B n T < c^3 T_"phys"$) constraints, polynomial dominance yields $Omega(n^(1\/3) T) < Omega(n^(1\/2) T) < Omega(n T)$ (`PvPCore.baryonic_exponent_staircase_dominance`) and finite de Sitter qubit ceiling $4 Lambda G^2 m_B^2 n^2 < 3 c^4$ (`PvPCore.no_unbounded_baryonic_qubits_in_desitter`).
]

= Homological Poincaré–Peierls Window $d in {2, 3}$ and the `BDL26` Audit

On the $d$-dimensional cubical torus $TT_ell^d = ("Fin" ell)^d$, $k$-cells $("mask", x)$ carry boundary $partial_k : C_k -> C_(k-1)$ and transpose coboundary $delta_k : C_k -> C_(k+1)$ over $FF_2$ satisfying $partial^2 = 0$, $delta^2 = 0$, CSS orthogonality $H_X H_Z^T = 0$, and exact Poincaré–Hodge duality $star compose partial = delta compose star$ (`PvPCore.hpw_cubical_boundary_sq_zero`, `PvPCore.hpw_css_orthogonality_all_d_k`, `PvPCore.hpw_dual_boundary_eq_coboundary`).

#theorem(title: [Cubical Poincaré–Peierls window $d in {2, 3}$, 4D Toric meta-checks, and `BDL26` horizon audit])[
  + *Classical $0$-form Ising surface tension:* For $1 <= m < ell$, the droplet $D_(d, ell, m) = [0, m)^d in C_0 (TT_ell^d)$ has exact edge-violation weight $|delta_0 (D_(d, ell, m))| = 2 d m^(d - 1)$ (`PvPCore.hpw_ising_droplet_boundary_weight`), unbounded iff $d >= 2$ (`PvPCore.hpw_ising_unbounded_iff`; $6 m^2$ in $d = 3$).
  + *Energy-$2$ logical strings in $d <= 3$ vs. 4D $(2, 2)$ Toric membranes:* For every $d in {2, 3}$ and $1 <= k <= d - 1$, $min(k, d - k) = 1$ yields a single-cell open-string trajectory $gamma_m$ of constant syndrome weight $2$ closing into a non-trivial logical operator $gamma_ell in ker partial_1 without "im" partial_2$ (`PvPCore.hpw_every_d_le_3_toric_code_has_energy_2_logical_path`; cf. @BT09 @CC08). At $d = 4, k = 2$ @DKLP02, no energy-$<= 2$ single-cell logical path exists (`PvPCore.hpw_d_ge_4_k2_no_energy_2_logical_path`), $m times m$ membranes have perimeter weight $4 m$ on both sectors (`PvPCore.hpw_toric4d_membrane_perimeter_4m`), and for $ell >= 4$ girth-$4$ loop conservation $partial_1 (partial_2 e_X) = 0$ forces $|s| >= 4$ for every nonzero syndrome (`PvPCore.hpw_toric4d_min_nonzero_syndrome_ge_4`), uniquely pinning $d in {2, 3}$ (`PvPCore.hpw_poincare_peierls_unique_window_2_3`).
  + *Cosmological audit of 3D translation-breaking codes (`PvPCore.hpw_parameterized_rescaling_desitter_refutation`, `PvPCore.hpw_bdl26_desitter_baryonic_refutation`):* While Bravyi–Haah @BH13 caps translation-invariant 3D stabilizer barriers at $O(log n)$, Balasubramanian, Davydova, and Lin @BDL26[§3.4, Eq. (115)] achieve asymptotic 3D passive single-qubit memory via multiscale perturbations of factor $lambda approx 5.4 times 10^(24)$ per step (leaving passive 3D non-Clifford computation open, @BDL26[§1.3]). Parameterizing over arbitrary $(lambda_"step", d, r_"steps", S_"cap")$ with $S_"cap" < (lambda_"step"^d)^(r_"steps")$, a single $(R_Z compose R_X)$ barrier-doubling round ($r_"steps" = 2, d = 3$) at $lambda = 5.4 times 10^(24)$ scales 3D ambient volume by $(lambda^3)^2 > 10^(148) > 10^(122)$, exceeding the de Sitter horizon ceiling, whereas homogeneous 3D Ising reaches barrier $600$ inside $10^3$ spins.
]

= Dephasing Liberation (`BQSkinCL`) and 4-Pass `IP`#sub[2] Holographic Separation

Thermal bath scattering across $ell^3$ Ising domains implements the computational-basis MASA projector $cal(D)_"bulk" (rho) = sum_tau (I_"skin" tensor ket(tau)bra(tau)) rho (I_"skin" tensor ket(tau)bra(tau))$ (`PvPCore.tci_bulkPinch_idempotent`), defining the physical hybrid architecture $"BQSkinCL"$ ($s_"q" = O(log n)$ coherent skin qubits + $c_"cl" = "poly"(n)$ dephased classical catalytic bits).

#theorem(title: [Dephasing liberation, 4-pass streaming $"IP"_2$ holographic inversion, and $6 S_"q"$ tightness])[
  + *Simultaneous strict dominance (`PvPCore.tci_bqskincl_strictly_dominates_both_cl_and_qcl`):* Unlike coherent $"QCL"$ (where `PvPCore.qcl_step_halt_prob_catalyst_independent` locks halting times across $tau$), the operational stepwise machine `TciStepwiseBQSkinCLMachine` freezes halted skin branches under per-step $cal(D)_"bulk"$ pinching and restores $sum_tau p_tau ket(tau)bra(tau)$ at a single uniform horizon even when $T(tau_1) != T(tau_2)$ (`PvPCore.tci_stepwise_bqskincl_uniform_horizon_restores`, `PvPCore.tci_coherent_vs_dephased_variable_time_dichotomy`). Meanwhile, every deterministic $"CL"^O$ query algorithm of _arbitrary_ bulk size $D_"bulk"$ collapses via pigeonhole minimum to a zero-catalyst decision tree (`PvPCore.tci_classical_catalytic_query_collapse`). On the product oracle $O_"match" times f_"skin"$, $"BQSkinCL"$ (`dSkin = 2^m dot 12`) succeeds with exact bulk restoration where both $"CL"$ and exact coherent $"QCL"$ provably fail.
  + *1-clean-bit 4-pass $"CL"$ vs. tight quantum entanglement-assisted and irreversible CPTP bounds:* On 4-pass streaming $(x, y, x, y)$ of $N$-bit strings, reversible CNOT/Toffoli updates $(tau xor x, "acc" xor chevron.l tau, y chevron.r, tau xor x, "acc" xor chevron.l tau, y chevron.r)$ compute $"IP"_2 (x, y)$ with $1$ clean bit, $0$ error, and exact restoration $tau_"final" = tau_0$ (`PvPCore.tci_four_pass_catalytic_ip2_exact`). Conversely: (i) proving $rho <= d_M (I_M tensor "Tr"_M (rho))$ by quadratic polarization yields the multi-round Nayak–Salzman @NS06 superdense bound $sum_x "Re" "Tr"(E_x rho_"Bob" (x)) <= D_(A -> B)^2$ for arbitrary unbounded prior entanglement, and @CvDNT98 phase kickback forces $(1 - 2 epsilon)^2 2^N <= 2^(6 S_"q")$ (`PvPCore.tci_cvdnt_four_pass_ip2_lower_bound`), _matched to within $1$ bit_ by an explicit 3-round EPR-superdense 4-pass unitary protocol solving $N = 6 S_"q" - 1$ bits with zero error (`PvPCore.tci_four_pass_epr_ip2_exponent_6_tight_dyadicQ`); and (ii) constructive fraction-free Gram–Schmidt on the $L^3 + 1$ bilinear sign factorization ($L = 4^(S_"q")$) proves $(1 - 2 epsilon)^2 2^N <= 2^(6 S_"q") + 1$ for _arbitrary irreversible 4-pass CPTP channels_ (`PvPCore.tci_irreversible_4pass_cptp_lower_bound`). Conditioned on the surface-cooling cap $eta S_"q" <= C_"surf" R^2$ and $6 C_"surf" + 3 eta < eta c_"vol" R$, $"CL"_(3+1"D")(R)$ succeeds at $0$ error while every surface-cooled quantum protocol fails at $epsilon <= 1\/4$ (`PvPCore.tci_3d_holographic_catalytic_inversion`).
]

= Weinberg–Witten, Graviton Gauge Quotients, and Reflective Closure

#theorem(title: [Algebraic Weinberg–Witten @WW80, graviton TT-quotient, and positive-mass multipole cancellation])[
  + *Spin-$1$ survival vs. spin-$2$ and spin-$3\/2$ annihilation:* Over $R[1\/2, sqrt(2)]$, let $R_45 in "SO"^+(1, 3)$ be the exact $45^degree$ rotation fixing opposite null momenta $p = (E, 0, 0, E), p' = (E, 0, 0, -E)$, and let $cal(L)(M) := R_45 M R_45^T$. Every $M in "Mat"_4 (R)$ satisfies $(cal(L) - cal(I))(cal(L)^2 + cal(I))(cal(L)^2 - sqrt(2) cal(L) + cal(I))(M) = 0$ (`PvPCore.wwr_R45_tensor2_annihilator`). Spin-$1$ transverse Maxwell stress tensors $M_+, M_times$ survive ($cal(L)^2 M = -M$, `PvPCore.wwr_emergent_spin1_stress_tensor_permitted`; cf. @LW05), whereas in-bulk spin-$2$ gravitons ($cal(L) M = -M ==> -4(2 + sqrt(2)) M = 0 ==> M = 0$, `PvPCore.wwr_weinberg_witten_spin2_stress_tensor_zero`) and spin-$3\/2$ gravitinos (`PvPCore.wwr_weinberg_witten_spin3half_stress_tensor_zero`) vanish identically.
  + *Universal harmonic de Donder gauge quotient across $d >= 1$:* Every symmetric harmonic perturbation $h in "Mat"_(d+1) (R)$ decomposes uniquely as $h = "embedTT"(h_perp) + delta_xi$ (`PvPCore.wwr_harmonic_gauge_quotient_decomp`, `PvPCore.wwr_tt_plus_pureGauge_unique`), yielding $0$ physical polarizations in $d = 1$ ($"AdS"_2$) and $d = 2$ ($"AdS"_3$), the exact $2$-dimensional $(E_+, E_times)$ basis in $d = 3$ ($"AdS"_4$, `PvPCore.wwr_d3_two_graviton_polarizations_exact`), and $((d + 1)(d - 2))\/2$ polarizations for general $d >= 2$ (`PvPCore.wwr_tt_basis_complete_and_indep`).
  + *Positive-mass $k$-cube parity multipole cancellation (`PvPCore.wwr_hypercube_parity_cancels_all_multipoles_lt_k`):* Placing $2^(k - 1)$ positive-mass baryons ($m_B > 0$) on even vs. odd parity vertices of ${0, 1}^k$ under any affine-linear embedding $L : R^k -> R^3$ equates $sum_(b " even") m_B P(L(b)) = sum_(b " odd") m_B P(L(b))$ for _every_ polynomial $P(x_1, x_2, x_3)$ of degree $< k$ (at $k = 3$, regular tetrahedra $T_+, T_-$ match mass $4 m_B$, zero dipole, and zero $3 times 3$ quadrupole tensor).
  + *`(-1) + (+1) = 0` holographic loop & Breuer descent:* Surface cooling ($d -> d - 1$, $2 + 1$D Chern–Simons-matter $"CFT"_3$ @ABJM08) + holographic radial emergence ($d - 1 -> d$, $"AdS"_4$ @BFV19) restores $(3 + 1)$D gravity while $r_"next"^3 <= C R^2$ ($0 < C < R$) forces $r_"next" < R$ and finite tower termination (`PvPCore.wwr_subhorizon_reflective_tower_terminates`), blocking self-instantiation paradoxes @Bre95.
]

= Baryogenesis Locks, `SM16`, Microscopic `SMG`, and the Tsirelson Firewall

#theorem(title: [Sakharov–Nanopoulos–Weinberg baryogenesis locks, Geng–Marshak/`Spin(10)` `SM16` uniqueness, and Tsirelson vs. van Dam])[
  + *Gauss exclusion, doubly-stochastic unitarity @TTWZ79, and 2-path interference @NW79:* Net cosmic baryon asymmetry $sum_v B_v > 0$ (required for massive 3D Peierls bulk matter) excludes any unbroken local $U(1)$ Gauss law on $B$ (`PvPCore.btf_nonzero_net_baryon_excludes_unbroken_local_gauss`). For any unitary $S$ ($P_(i -> f) = |S_(f, i)|^2$) and $C P T$ involution $B(overline(i)) = -B(i)$, row-sum unitarity $sum_i P_(i -> f) = 1$ forces $2 sum_(i, f) P_(i -> f) B(f) = 0$ even when $B$ and $C P$ are violated (`PvPCore.btf_unitarity_alone_kills_maxent_baryogenesis`), mandating out-of-equilibrium entropy export (`PvPCore.btf_cpt_boltzmann_equilibrium_zero_baryogenesis`). Moreover, tree-level $C P$ asymmetry vanishes ($|g A|^2 - |overline(g) A|^2 = 0$), while two-path interference obeys $|g_1 A_1 + g_2 A_2|^2 - |overline(g)_1 A_1 + overline(g)_2 A_2|^2 = -4 "Im"(g_1 overline(g)_2) "Im"(A_1 overline(A)_2)$ (`PvPCore.btf_two_path_cp_asymmetry_interference_law`).
  + *Geng–Marshak hypercharge uniqueness @GM89, $"Spin"(10)$ chiral spinor generation, and unique sterile singlet `SM15` $->$ `SM16`:* On symbolic integer hypercharges $(y_Q, y_u, y_d, y_L, y_e)$ for $(3, 2) plus.o (overline(3), 1)^2 plus.o (1, 2) plus.o (1, 1)$, substituting linear anomaly cancellation into $U(1)_Y^3 = 0$ factors identically as $-18 y_Q (y_u + 4 y_Q)(y_u - 2 y_Q) = 0$, uniquely selecting the Standard Model ratios $(1, -4, 2, -3, 6)$ up to scale, $u_R^c <-> d_R^c$ swap, and the vectorlike $y_Q = 0$ branch (`PvPCore.btf_geng_marshak_sm15_hypercharge_uniqueness`). On `SM15`, $S U(2)_L^2 U(1)_(B+L) = +12 != 0$ enables sphalerons while $(B - L)_3$ has $"Grav"^2 = -3$ and $U(1)_(B-L)^3 = -27$; because $4(q^2 + 3 q + 9) = (2 q + 3)^2 + 27 > 0$, $nu_R^c$ ($q = +3$) is the _unique_ neutral Weyl singlet cancelling both (`PvPCore.btf_unique_singlet_completing_sm16`), and the entire `16`-state `SM16` table is generated directly from $"Spin"(10)$ even Fock bitstrings $Lambda^"even" (CC^5)$ via $Y_6 = -2 |b_c| + 3 |b_w|$ and $(B - L)_3 = 3 - 2 |b_c|$ (`PvPCore.btf_spin10_even_spinor_generates_sm16`).
  + *Tsirelson $2 sqrt(2)$ firewall @Tsi80 versus van Dam `PR-box` collapse @vD05:* For commuting symmetric involutions $A_i^2 = B_j^2 = I$ ($[A_i, B_j] = 0$), $C_"CHSH"^2 = 4 I - [A_0, A_1][B_0, B_1]$ (`PvPCore.btf_landau_chsh_sq_identity`) and $S_0^T S_0 + S_1^T S_1 = 4 I - sqrt(2) C_"CHSH"$ (`PvPCore.btf_tsirelson_sum_of_squares`) lock $chevron.l psi, C_"CHSH" psi chevron.r <= 2 sqrt(2) norm(psi)^2$ (saturated by $2 sqrt(2)$ on $ket(Phi^+)$), preserving $q >= ceil(N\/2)$ for 1-way entanglement-assisted $"IP"_2$ (`PvPCore.btf_oneway_quantum_ip2_requires_half_N_qubits`). By contrast, $N$ no-signaling Popescu–Rohrlich boxes @PR94 ($"CHSH" = 4$) evaluate $"IP"_2 (x, y)$—and every distributed Boolean function—in $1$ classical bit $m = xor.big_j a_j$ (`PvPCore.btf_vandam_prbox_1bit_ip2_exact`), shattering any fixed $O(R^2)$ holographic boundary.
]

#theorem(title: [Microscopic quartic Symmetric Mass Generation: $"Cl"_(8, 0)(ZZ)$, $N_f in {2, 4, 6}$ obstructions, and `16`-mode `SM16` weld @FK10 @WW20 @WY22])[
  + *Real Bott representation $"Cl"_(8, 0)(ZZ) tilde.equiv M_16 (RR)$ & bilinear forbiddance:* Eight explicit $16 times 16$ signed-permutation Majorana involutions $gamma_0 = X_2 tensor I_8, gamma_k = E_2 tensor alpha_k$ satisfy $gamma_a^T = gamma_a$, ${gamma_a, gamma_b} = 2 delta_(a b) I_16$, and $P_8 = gamma_0 dots.c gamma_7 = Z_2 tensor I_8$ (`PvPCore.smg_gamma_clifford_relations`, `PvPCore.smg_fermionParity_eq_Z_kron_I8`), while all $28$ Hermitian mass bilinears $i gamma_a gamma_b$ are $T$-odd and force every $T$-even quadratic Hamiltonian to collapse to $c_0 I_16$ (`PvPCore.smg_quadratic_mass_forbidden`).
  + *Exact $N_f in {2, 4, 6}$ BDI Kramers/parity no-gos:* Every Hermitian, $T$-even, parity-preserving Hamiltonian collapses to $c_0 I_2$ at $N_f = 2$ (`PvPCore.smg_nf2_clifford_and_teven_trivial`), to $"diag"(a, b, b, a)$ with 2-fold degeneracy per parity sector at $N_f = 4$ ($T^2 = -I_4$, `PvPCore.smg_nf4_every_teven_even_hamiltonian_degenerate`), and commutes with $J_6 = alpha_0 dots.c alpha_5$ ($J_6^T = -J_6, J_6^2 = -I_8$) enforcing 2-fold real/complex Kramers-parity doublets at $N_f = 6$ (`PvPCore.smg_nf6_quartic_hamiltonian_double_degeneracy`, `PvPCore.smg_nf6_complex_kramers_parity_doublet`).
  + *Fidkowski–Kitaev `[8,4,4]` $"Spin"(7)$ gap $Delta E = 14$ and two-octet `16`-mode `SM16` weld:* Summing the $14$ commuting `[8,4,4]` extended-Hamming 4-Majorana stabilizers gives $H_"FK" = I_16 + P_8 - 2 Omega Omega^T$ (`PvPCore.smg_fkH_exact_rank1_projector_form`, spectrum $[-14, 0^(times 8), +2^(times 7)]$, $norm(Omega)^2 = 8$) and $(8 H_"FK" + 14 Omega Omega^T)^2 = 16(8 H_"FK" + 14 Omega Omega^T)$, proving universal variational gap $Delta E = 14$ ($Delta E_"even" = 16$), strict 1D uniqueness $8 psi = chevron.l Omega, psi chevron.r Omega$, and vanishing of all $8$ single-Majorana and $28$ bilinear condensates (`PvPCore.smg_fkH_unique_gapped_ground_state`, `PvPCore.smg_fkGroundState_zero_bilinear_condensates`). On $R^(16 times 16)$, the two-octet sum-of-squares decomposition $64(H_16 + 28 I_256) = 8(M_"gap" tensor I_16) + 8(I_16 tensor M_"gap") + 14(Q tensor Q) + 14(64 I_256 - Omega_16 Omega_16^T)$ gaps all `16` modes at $Delta E = 14$ with zero intra/inter-block condensates, synchronized iff $q = 3$ (`SM16 = SM15 + nu_R^c`, `PvPCore.smg_chiral_16mode_mirror_gapping_and_sm16_weld`).
]

= Mechanized Verification Scope and Limits of the Statements (`lean/PvPCore` and `rust/`)

Every algebraic, chain-complex, Gram-PSD, Lorentz-representation, chiral-anomaly, Clifford-SMG, and sum-of-squares theorem in Sections 1–6 is kernel-checked in Lean 4.36.0 inside `lean/PvPCore` with *zero* `Classical.choice`, *zero* `sorryAx`, and *zero* `Lean.ofReduceBool` (depending at most on `[propext, Quot.sound]`), accompanied by bit-packed Rust engines (`homological_peierls.rs`, `catalytic_ip2_stream.rs`, `smg_majorana16.rs`, and golden-vector parity suite `GoldenVectorAssurance.lean` / `test_lean_golden_vectors.rs`) plus `PvPBridge` semantic embeddings (`ComplexPair DyadicQ` $arrow.r.hook$ $CC$, `tci_IsGramPSD` $=>$ `Matrix.PosSemidef`).

*Demarcation of mechanized depth versus physical hypotheses and arithmetic corollaries:*
- *Self-contained operator, homological, and Clifford algebra:* Complex Pauli-Parseval $D_C$-cancellation (Theorem 1(1)), Kogut–Susskind arbitrary-graph CHR completeness & Rung-3 moment locking (Theorem 2(2)), cubical $partial^2 = 0$, Ising $2 d m^(d-1)$ surface tension, $d <= 3$ energy-$2$ Toric strings, & 4D girth-$4$ meta-checks (Theorem 3(1)–(2)), stepwise `BQSkinCL` restoration, Gram-PSD multi-round Nayak–Salzman/CvDNT, fraction-free Gram–Schmidt CPTP rank, & $N = 6 S_"q" - 1$ EPR tightness (Theorem 4), the Weinberg–Witten $R_45$ annihilator, harmonic TT gauge quotient, & $k$-cube multipole parity cancellation (Theorem 5(1)–(3)), TTWZ doubly-stochastic unitarity, 2-path CP interference, Geng–Marshak/`Spin(10)`/`nu_R^c` uniqueness, & Tsirelson vs. van Dam (Theorem 6), and $"Cl"_(8,0)(ZZ)$ $N_f < 8$ Kramers obstructions & `[8,4,4]`/`16`-mode quartic SMG gaps (Theorem 7) are proved unconditionally from algebraic first principles.
- *Hypothesis-conditional & dimensional-bookkeeping corollaries:* In `wwr_fivefold_d3_singleton`, `wwr_ttDim` and the Peierls window rest on Theorems 3 and 5(2), whereas `wwr_ymRenormalizable` is linear mass-dimension power-counting, Ehrenfest stability rearranges symbolic effective-potential hypotheses, and `wwr_sharpHuygensLightcone` ($d mod 2 = 1 and d >= 3$) encodes Hadamard's odd-dimension wave-equation criterion as an input predicate rather than deriving Green functions in Lean. Likewise, the $(3+1)$D scaling staircase and de Sitter cap (`baryonic_exponent_staircase_dominance`, `no_unbounded_baryonic_qubits_in_desitter`), the `BDL26` rescaling refutation (`hpw_parameterized_rescaling_desitter_refutation`), the Breuer descent termination (`wwr_subhorizon_reflective_tower_terminates`, conditioned on the holographic scaling recurrence `hStep`), and the $(3+1)$D streaming threshold (`tci_3d_holographic_catalytic_inversion`, conditioned on the surface-cooling inequality `hCool`) are ordered-ring / integer corollaries of externally supplied physical resource laws (alongside @BDR20 qubit MLSI and the continuous $"AdS"_4 \/ "CFT"_3$ dictionary @ABJM08 @BFV19). Finally, Theorem 7 proves zero-dimensional and two-site ($256 times 256$) microscopic quartic gapping; non-perturbative `(3+1)D` continuum chiral lattice RG flow (where $dim[psi^4] = 6 > 4$) and dynamical chiral gauge coupling remain open frontiers.

#figure({
  set text(size: 7.7pt)
  set par(justify: false)
  table(
    columns: (1.28fr, 2.38fr, 1.18fr),
    inset: 4.1pt,
    align: (left, left, left),
    [*Result in this paper*], [*Verified Lean 4 declarations (`PvPCore`)*], [*Module & Rust suite*],
    [Theorems 1–2: Complex/unbalanced local-depol $D_C$-cancellation, arbitrary-graph CHR Gauss lock, & $(3+1)$D staircase], [`complex_closed_box_noisy_bqcl_depth_collapse`\ `complex_unbalanced_noisy_bqcl_distinguishability_collapse`\ `boundary_cooling_area_law_sub_volume`\ `kogutSusskind_chr_completeness`\ `rung3_local_gauss_marginal_catalysis_locks_all_moments`\ `plaquette_magnetic_loop_escapes_rung3_lock`\ `baryonic_exponent_staircase_dominance`\ `no_unbounded_baryonic_qubits_in_desitter`], [`BaryonicPhysicsBounds.lean` (`Choice`-free)],
    [Theorem 3: Cubical $partial^2 = 0$, Ising $2 d m^(d-1)$, $d <= 3$ energy-2 strings, 4D girth-4 meta-checks, & parameterized `BDL26` audit], [`hpw_cubical_boundary_sq_zero`\ `hpw_css_orthogonality_all_d_k`\ `hpw_ising_droplet_boundary_weight`\ `hpw_every_d_le_3_toric_code_has_energy_2_logical_path`\ `hpw_toric4d_membrane_perimeter_4m`\ `hpw_toric4d_min_nonzero_syndrome_ge_4`\ `hpw_poincare_peierls_unique_window_2_3`\ `hpw_parameterized_rescaling_desitter_refutation`], [`HomologicalCatalyticWindow.lean` (`Choice`-free) + `homological_peierls.rs`],
    [Theorem 4: `BQSkinCL` dominance, 4-pass Toffoli $"IP"_2$, tight $6 S_"q" - 1$ EPR-superdense & irreversible CPTP bounds], [`tci_stepwise_bqskincl_uniform_horizon_restores`\ `tci_coherent_vs_dephased_variable_time_dichotomy`\ `tci_bqskincl_strictly_dominates_both_cl_and_qcl`\ `tci_four_pass_catalytic_ip2_exact`\ `tci_cvdnt_four_pass_ip2_lower_bound`\ `tci_four_pass_epr_ip2_exponent_6_tight_dyadicQ`\ `tci_irreversible_4pass_cptp_lower_bound`\ `tci_3d_holographic_catalytic_inversion`], [`ThermodynamicCatalyticInversion.lean` (`Choice`-free) + `catalytic_ip2_stream.rs`],
    [Theorem 5: Weinberg–Witten $R_45$ annihilator, TT graviton quotient, $k$-cube parity multipoles, & $d = 3$ singleton], [`wwr_R45_tensor2_annihilator`\ `wwr_emergent_spin1_stress_tensor_permitted`\ `wwr_weinberg_witten_spin2_stress_tensor_zero`\ `wwr_harmonic_gauge_quotient_decomp`\ `wwr_d3_two_graviton_polarizations_exact`\ `wwr_hypercube_parity_cancels_all_multipoles_lt_k`\ `wwr_subhorizon_reflective_tower_terminates`\ `wwr_fivefold_d3_singleton`], [`ReflectiveInstantiationFixedPoint.lean` (`Choice`-free)],
    [Theorem 6: Sakharov/TTWZ unitarity, 2-path interference, Geng–Marshak/`Spin(10)`/`SM16` uniqueness, & Tsirelson vs. van Dam], [`btf_nonzero_net_baryon_excludes_unbroken_local_gauss`\ `btf_unitarity_alone_kills_maxent_baryogenesis`\ `btf_two_path_cp_asymmetry_interference_law`\ `btf_geng_marshak_sm15_hypercharge_uniqueness`\ `btf_spin10_even_spinor_generates_sm16`\ `btf_unique_singlet_completing_sm16`\ `btf_tsirelson_sum_of_squares`\ `btf_oneway_quantum_ip2_requires_half_N_qubits`\ `btf_vandam_prbox_1bit_ip2_exact`], [`BaryogenesisTsirelsonFirewall.lean` (`Choice`-free)],
    [Theorem 7: $"Cl"_(8,0)(ZZ)$ Bott Majoranas, $N_f in {2,4,6}$ Kramers no-gos, `[8,4,4]` $"Spin"(7)$ gap $Delta E = 14$, & `16`-mode `SM16` weld], [`smg_gamma_clifford_relations`\ `smg_quadratic_mass_forbidden`\ `smg_nf4_every_teven_even_hamiltonian_degenerate`\ `smg_nf6_quartic_hamiltonian_double_degeneracy`\ `smg_fkH_exact_rank1_projector_form`\ `smg_fkH_unique_gapped_ground_state`\ `smg_fkGroundState_zero_bilinear_condensates`\ `smg_chiral_16mode_mirror_gapping_and_sm16_weld`], [`SymmetricMassGeneration.lean` (`Choice`-free) + `smg_majorana16.rs`],
  )
},
  caption: [Correspondence between mathematical results in this paper and verified `Classical.choice`-free Lean 4 declarations.],
)

#bibliography("refs.bib", title: "References", style: "association-for-computing-machinery")
