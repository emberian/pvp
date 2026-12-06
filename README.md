# pvp — Algebraic, Non-Archimedean, & Bit-Sliced Probes at the `P` vs. `PromiseBQP` Boundary

**`pvp`** is an adversarial mathematical laboratory, standalone complexity-theory paper, zero-dependency **Rust 1.98** bit-sliced algebraic engine (`rust/`), and zero-`sorry` **Lean 4.36.0** formalization suite (`lean/PvPCore/`) investigating the structural fault lines between classical reversible/catalytic computation (`P`, `CL`, `CLP`) and quantum interference (`PromiseBQP`, `BQCSPACE`, `DQC1`, `TFNP ∩ FBQP`).

Every claim in this repository is built over **exact finite rings** ($\mathbb{Z}[1/\sqrt{2}]$, $\mathbb{Z}[\phi]$, $\mathbb{Z}[\zeta_{10}]$, $\mathbb{F}_{2^m}$, and the $2$-adic DVR $\mathbb{Z}[\sqrt{2}]_{(\sqrt{2})}$), stress-tested at high throughput by a native **Rust 2024** bit-sliced engine (`11.16 × 10^9` cubic $\mathbb{F}_2$ points/sec, `1.97 × 10^9` weight-4 Walsh tuples/sec, `4.0 µs` Hensel/Newton DVR Smith Normal Form) alongside Python/Z3 probes, and certified in **Lean 4.36.0** (`lean/PvPCore/`, `17` modules, zero external dependencies, zero `sorryAx`, **`300` flagship theorems** verified via `#print axioms` in `PvPCore/AxiomAudit.lean`—**`265` free of `Classical.choice`**).

---

## Standalone Paper (`paper/`)

- **[Limits on Quantum Catalytic Space Collapse: Uniform Oracle Separations and Two-Qubit Commutator Trees](paper/quantum_catalytic_space_monogamy.pdf)** ([source `.typ`](paper/quantum_catalytic_space_monogamy.typ), [`refs.bib`](paper/refs.bib))
  - Examines **Conjecture 1 (Space Collapse)** of Folkertsma, Mertz, Strelchuk, and Subramanian (`arXiv:2609.40144`, Sept 2026):
    1. **Uniform Relativized Approximate Space Collapse (`URASC`) Fails:** Via Shao's $DQC_s$ sensitivity bound (`arXiv:2611.26231`) and Girish–Raz–Zhan Fourier growth (`GRZ21`) over the maximally mixed catalyst $\rho_0 = |0^s\rangle\langle 0^s| \otimes (I_{2^c}/2^c)$ relative to controlled phase oracles, the 1-qubit family $U_O = Z^{\mathrm{Forr}(O)}$ has clean oracle circuits of size $T_0 = \Theta(m^5)$, depth $O(\log m)$, and error $2^{-\Omega(m^2)}$, whereas every catalytic oracle circuit with $s$ clean qubits and *any* $c$ catalytic qubits achieving error $\le 1/6$ requires $T^2 \cdot 2^s = \Omega(2^{m/2})$ ($T = 2^{\Omega(T_0^{1/5})}$ at $s = O(1)$; $N \le 12 T \cdot 2^s$ on $\mathrm{OR}_N$). Section 4.4 (`ExactSpaceCollapse.lean`) formalizes two exact ($\delta = 0$) `{H, T, CNOT}` clean routes—4-query signed bent-shift pairs matching all degree-$\le 3$ Walsh moments ($\Delta_4 = (2^{m-1}-1)^{-1} = \Theta(1/N)$) and 12-query Chebyshev-$T_3$ plateaued pairs.
    2. **Two-Wire Commutator Trees:** $s = 1$ clean qubit and $c = 1$ catalytic qubit evaluate every depth-$h$ De Morgan `AND`/`OR` formula as phase-exact $X^{f(x)} \otimes I_2$ in $4^h$ bit-flip queries over $\mathbb{Z}[1/\sqrt{2}]$ (`chAndTree_correct`, `chOrTree_correct`), whereas 1 quantum wire (phase-exact) or 2 classical $S_4 = \mathrm{AGL}(2, \mathbb{F}_2)$ wires compute only $\mathbb{F}_2$-affine functions (`no_s4_classical_2wire_catalytic_and`) and 3 classical $S_8$ wires suffice.
    3. **Output Tangent Rank:** Under exact restoration, smooth pure-state preparation families have Hessian rank $\le 2(2^s - 1) = \dim_{\mathbb{R}} \mathbb{C}P^{2^s-1}$ (`sum_sq_hessian_eq_two_gram`, `no_r_by_m_pos_diag_gram_ordered_ring`), tightly achieved by Givens star circuits.

---

## 1. Flagship Mathematical & Structural Findings

| Frontier | Exact Dichotomy / Mechanism Discovered | Verified Lean & Rust Modules |
| :--- | :--- | :--- |
| **Causal `FinGoI` Monotones: Archimedean Collapse vs. $\sqrt{2}$-Adic Survival** | Under the exact Householder causal wire contraction $U(V, r) = (1 \oplus V)R(r) \mapsto V$, **every** smooth/polynomial function of $U_{ab}^2$ (including the entire bipartite motif ring of arbitrary degree and $H_{\mathrm{bs}}$) collapses to $\Phi \equiv 0$ via unshielded $\mathfrak{so}(k)$ Lie-tangent variation (`lie_tangent_bulk_first_variation`), dying at $m=3\to 2$ over $\mathbb{Q}$ and $m=4\to 3$ (`sde = 4`) over dense $O(3, \mathbb{Z}[1/\sqrt{2}])$ while surviving on $O(2, \mathbb{Z}[1/\sqrt{2}]) \cong D_8$ by mod-8 octagonal finiteness (`dyadic_unit_circle_finite_octagon`) and continuous-$S^1$ crown SOS (`deficitCrown8_hadamard2_sos`). Passing to the finite place $\mathfrak{p} = (\sqrt{2})$ in $O(m, \mathbb{Q}_2(\sqrt{2}))$ cures this completely: the **Bruhat–Tits DVR Smith Normal Form fuel gauge $\mathcal{V}_{\sqrt{2}}(U) = \max_{|S|=|T|} \mathrm{sde}(\det U_{S,T}) = \sum_{e_i > 0} e_i$** (`O(m^3)`) is faithful ($\mathcal{V}_{\sqrt{2}}(U) = 0 \iff U \in B_m$), counts exact ray Hadamards $\mathcal{V}_{\sqrt{2}}(H_2^{\oplus k} \oplus P) = k$, exposes the $17\times 17$ Householder 32-butterfly camouflage ($\mathcal{V}_{\sqrt{2}}(U_{17}) = 8 \ge 6 = \mathcal{V}_{\sqrt{2}}(V_{16})$), and is unconditionally monotone via $\det(V_{S,T}) = \det(U_{S,T}) - \det(U_{\{0\}\cup S, \{0\}\cup T})$ (`det_rank1_border_identity`, `minor_sde_monotone_contractWire0`). | `PositivMonotone.lean`, `rust/src/dvr_snf.rs`, `monotone_foundry.py` |
| **Cubic $\mathbb{F}_2$ Phase-Hypergraphs & `coPromiseBQP` Refutation Hierarchy** | Compiling `{Toffoli, H}` eliminates $2^n$ matrices in favor of $v = h - n$ cubic exponential sums: $h=2n$ lies in $\mathsf{P}$ (Viola PRGs), whereas $h=3n$ compiles identically to **Cubic Forrelation** (`two_sandwich_cubic_forrelation`), saturated at unit amplitude by Gold's cubic APN bent function $\mathrm{Tr}(x_1 x_2^3)$ (`gold_cubic_forrelation_unit_amplitude`, `goldBent10_walsh_sq_eq_1024`). Every Gowers $U^3$ derivative drops to degree $\le 2$ (`cubic_deriv1_is_quadratic`) with $a \in \mathrm{rad}(B_a)$ (`trilinear_radical_contains_dir`). For vanishing circuits ($\langle 0^n|U|0^n\rangle = 0$), an invertible $22\times 22$ $\mathbb{F}_2$ Reed–Muller witness (`no_affine_bijection_flips_P_no_affine`) strictly separates general vanishing cubics above both translation-flip and $\mathrm{AGL}(v, \mathbb{F}_2)$ involution certificates. | `CubicPhase.lean`, `rust/src/cubic_f2.rs` |
| **Mask-Free $\mathsf{TFNP} \cap \mathsf{FBQP}$ vs. Underdetermined MQ Collapse** | Reed–Solomon Yamakawa–Zhandry eliminates classical Hoeffding sampling without secret wire masks (`yzPostQftAmp_vanishes_outside_code`, `hashWalsh_nonzero_error_mass`), **unless** the per-symbol hashes $h_i : \mathbb{F}_{2^m} \to \mathbb{F}_2$ have shallow $\mathbb{F}_2$-degree $\le 2$: computable division-free $\mathbb{F}_2$ Gaussian elimination (`exists_n_dim_isotropic_subspace_of_sq_le`, $N \ge n^2$, and root-pinned `reed_solomon_pinned_isotropic_subspace` whenever **$m \ge 4(n-k)$** at rate $k/n \ge 1/2$) constructs a common isotropic subspace collapsing all quadratic constraints to an affine linear system in `< 0.6 ms` (`P`), whereas degree $\ge 3$ / inversion hashes $z^{2^m-2}$ break 2-body isotropy (`high_degree_andAll_isotropic_yet_non_affine`). | `TotalSearchMQ.lean`, `rust/src/mq_yz.rs` |
| **Crystallographic Anyons & Higher-Moment $k$-Design Impostors** | Across all Temperley–Lieb levels $r \ge 3$, $\delta_r^2 \in \mathbb{Q} \cap (0,4) \iff r \in \{3, 4, 6\}$ (`crystallographic_all_levels_dichotomy`): $r=5,7,8$ flip conjugate $SU(p,q)$ forms while $r=6$ ($\delta=\sqrt{3}$) lands in qutrit Clifford $\mathrm{Cl}_m(3)$ ($F_{1..2} = 1, 2$, Wigner $\ge 0$). Extending this to the **$k$-Design Impostor Ladder** (`ExactSpaceCollapse.lean`, `bent_impostor.rs`) certifies $k=1$ Pauli ($F_2 = 4^n > 2$), $k=2$ $r=6$ $\mathrm{Cl}_m(3)$ ($F_3 = 8 > 6$), $k=3$ qubit $\mathrm{Cl}_n(2)$ (`clifford_stabilizer_exact_3design`, snapping at $k=4: 30 > 24$ where magic $M_2$ lives), the $d=4$ Witting $\mathrm{PSp}(4,\mathbb{F}_3)$ barrier ($F_4 = 25 = 4!+1$), and the $d=2$ binary icosahedral $2I \subset SU(2)$ **5-design** in $\mathbb{Z}[\phi]$ (`twoI_exact_5design_and_k6_snap_zphi`, Catalan $C_{1..5} = 1,2,5,14,42$, snapping to $133 = C_6+1$ at $k=6$). | `Crystallographic.lean`, `GaloisJW4.lean`, `ExactSpaceCollapse.lean`, `rust/src/bent_impostor.rs`, `sporadic_physics.py` |
| **Krylov Blindness, Squier $H_2$, & White-Box Forrelation PvP** | Commutative-ring Feynman–Kitaev clocks stay inside Krylov dimension $\le 2(T+1)$ with $2T$ gate-blind Hankel moments (`fk_circuit_krylov_invariant`); `ChainComplex3` separates $H_2 \neq 0$ (`twoTetra_H2_nonzero`) from critical-triple coboundary obstructions; and unmasked Kloosterman/Artin–Schreier Forrelation yields to $O(1/\varepsilon^2)$ Hasse–Weil/Hoeffding point-counting (`kloosterman_triple.py`), while symplectic-FWHT $\Omega_{\mathrm{MASA}}(U) = 0 \iff U = C_1 D P C_2$ catches global Clifford spoofs (`two_masa_jarzynski.py`). | `KrylovSquier.lean`, `kloosterman_triple.py`, `artin_schreier_otoc.py`, `two_masa_jarzynski.py` |

---

## 2. High-Velocity Zero-Dep Rust Engine (`rust/` — `pvp-core-rs`)

Pure Rust 2024 (`rustc 1.98`, zero external crate dependencies, cold `--release` build `1.2s`):

- **`dvr_snf.rs`:** Exact `i128` $\mathbb{Z}[\sqrt{2}]$ arithmetic and Hensel/Newton $\bmod\,2^{32}/2^{64}/2^{128}$ DVR Smith Normal Form computing $\mathcal{V}_{\sqrt{2}}(U)$ in `4.0 µs` per $32 \times 32$ matrix (`4,000` random causal contractions verified in `16.0 ms` with `0` violations).
- **`cubic_f2.rs`:** `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` hypergraph compiler, `0.63 ms` `512`-variable bit-sliced Dickson + Arf Clifford solver, and `[u64; 4]` Gray-code cubic exponential-sum sweeper (`1.50 ms` for $v = 24$, $1.67 \times 10^7$ points = `11.16 × 10^9` pts/sec on 1 core).
- **`mq_yz.rs`:** `GF(2^m)` Reed–Solomon + Berlekamp–Welch dual decoder, mask-free `P` verifier, and `0.54 ms` `u64`-packed isotropic-subspace linearizer breaking $N=112$-bit quadratic YZ hashes vs. `0%` forgeries on degree-15 inversion hashes.
- **`bent_impostor.rs`:** `5.42 ms` `u64` `popcnt` Walsh scanner over all $\binom{128}{4} = 10,668,000$ weight-4 tuples at $m = 6$ ($N = 64$ cubic bent pairs, verifying $\Delta_4 = (2^{m-1}-1)^{-1} = 1 \to 1/7 \to 1/31$), plus exact `u128` / $\mathbb{Z}[\phi]$ frame potentials across the $k = 1 \dots 5$ impostor hierarchy.

---

## 3. Repository Layout

```text
├── paper/
│   ├── quantum_catalytic_space_monogamy.typ # Referee-tightened Typst manuscript
│   ├── quantum_catalytic_space_monogamy.pdf # Compiled PDF (typst 0.15+)
│   └── refs.bib                             # Verified bibliography
├── rust/                                    # Zero-dep Rust 2024 bit-sliced engine (pvp-core-rs)
│   ├── Cargo.toml
│   ├── src/{lib,dvr_snf,cubic_f2,mq_yz,bent_impostor}.rs
│   └── tests/{test_dvr_snf,test_cubic_f2,test_mq_yz,test_bent_impostor}.rs
├── lean/
│   ├── PvPCore.lean                         # Root Lean 4.36.0 entry point (17 modules, 0 deps, 0 sorrys)
│   └── PvPCore/
│       ├── Algebra.lean                     # CommRingOps, LinearOrderedCommRing, polymorphic finSum/Mat
│       ├── Tactics.lean                     # Choice-free reflective sparse-polynomial normalizer poly_ring_r
│       ├── Dyadic.lean                      # Z[1/sqrt(2)], DyadicQ, canonical reduce, sde_spec
│       ├── ZPhi.lean                        # Unified Z[phi] ordered ring & Zeta10 bridge
│       ├── GoldenTL.lean                    # Z[zeta_10], JW_4 q-dim units, Kauffman-Artin braids
│       ├── GaloisJW4.lean                   # SU(2)<->SU(1,1), sigma^10=1, 14-diagram TL_4(phi) & JW_4
│       ├── Crystallographic.lean            # Master r in {3,4,6} rational-root dichotomy & SU(p,q) flips
│       ├── FinGoI.lean                      # Nilpotent trace trap, SubPerm closure, phase-oracle invisibility
│       ├── PositivMonotone.lean             # Householder GoI master eq, Lie-tangent kills, octagon, minor sde
│       ├── Catalytic.lean                   # Perm DQC1 cardinality collapse & fractional ctrlH4 witness
│       ├── CatalyticMonogamy.lean           # Ordered-ring Bareiss Gram, H=2J^T J, BCKLS, 2-wire AND/OR vs S_4
│       ├── SensitivityBounds.lean           # N <= 12 T 2^s OR bound, Walsh double count, trace cancellation
│       ├── ExactSpaceCollapse.lean          # Chebyshev-T3 exact amp, bent-shift orthogonality, k-design ladder
│       ├── CubicPhase.lean                  # Cubic F_2 compiler, rad(B_a), 3-rung coPromiseBQP, Gold APN n=6,10
│       ├── TotalSearchMQ.lean               # Constructive F_2 isotropic MQ collapse, RS root-pinning, YZ purity
│       ├── KrylovSquier.lean                # CommRingOps FK Krylov invariance & ChainComplex3 H_2/H^2
│       └── AxiomAudit.lean                  # Unified #print axioms audit across all 300 flagship theorems
├── src/pvp_core/                            # Spectral, continuous-group, & Z3 Python modules
├── notes/                                   # Mathematical derivations & Apple Silicon benchmark ledgers
└── tests/                                   # Deterministic Python/Z3 test suites
```

---

## Verification

```bash
# 1. Zero-sorry Lean 4.36.0 kernel build + 300-theorem #print axioms audit (265 Choice-free)
cd lean && lake build && cd ..

# 2. Zero-dep Rust 1.98 narrow --release integration & benchmark suites (< 0.5s runtime)
cd rust
for t in test_dvr_snf test_cubic_f2 test_mq_yz test_bent_impostor; do
    cargo test --release --test "$t"
done
cd ..

# 3. Compile Typst paper
cd paper && typst compile quantum_catalytic_space_monogamy.typ && cd ..

# 4. Run Python/Z3 verification suites
for t in tests/test_*.py; do PYTHONPATH=src python3 "$t"; done
```
