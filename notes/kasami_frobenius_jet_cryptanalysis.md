# Characteristic-2 Frobenius-Truncated Jet Algebra, Quadratic Derivative-Span Stabilizer Cryptanalysis of Scrambled Kasami Bent Functions, and the Multi-Monomial Escape Frontier

This note documents the mechanized algebraic theorems in `lean/PvPCore/KasamiFrobeniusJets.lean` and the accompanying Rust cryptanalysis and multi-monomial benchmarks in `rust/src/kasami_jet_crypt.rs` and `rust/tests/test_kasami_jet_crypt.rs`.

---

## 1. Characteristic-2 Frobenius-Truncated Jet Algebra `J_2(n)` (Lean 4)

For any dimension `n`, consider the truncated polynomial ring
$$J_2(n) := \mathbb{F}_2[z_1, \dots, z_n] / (z_1^2, \dots, z_n^2) \cong \Lambda^\bullet(\mathbb{F}_2^n).$$
Because `+1 = -1` in characteristic `2`, `J_2(n)` is simultaneously commutative and exterior: multiplying bitmask monomials `m_1, m_2 in Fin (2^n)` yields `m_1 | m_2` when `m_1 & m_2 = 0` and `0` otherwise. In `PvPCore.KasamiFrobeniusJets` (constructive, `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`), we establish:

1. **Commutative Exterior Ring Structure (`kfj_jetMul_comm`, `kfj_jetMul_assoc`, `kfj_jetMul_homog`):**
   `kfj_jetAdd` and `kfj_jetMul` form a commutative associative unital graded `F_2`-algebra with monomial degree `kfj_maskDeg` (Hamming weight).
2. **Maximal-Ideal and Linear 1-Jet Nilpotence (`kfj_jet_sq_zero_of_const_false`, `kfj_linear_jet_sq_zero`):**
   Every element `f in J_2(n)` with zero constant term satisfies `f * f = 0`: every diagonal bitmask `m != 0` fails disjointness (`m & m = m != 0`), while off-diagonal pairs `(m_1, m_2)` and `(m_2, m_1)` cancel under XOR via `w3ef_finXor_symm_zero_diag`. In particular, every homogeneous linear 1-jet `l = sum_i c_i z_i` satisfies `l * l = 0`.
3. **Universal Property and `GL(n, F_2)` Graded Automorphism (`kfj_jetSubst_mul`, `kfj_gl_induces_jet_automorphism`, `kfj_gl_exterior_annihilator_equiv`):**
   Any family of nilpotent jets `L : Fin n -> J_2(n)` (`L_i * L_i = 0`) induces a ring homomorphism `kfj_jetSubst L : J_2(n) -> J_2(n)`. Setting `L_i = sum_j A_{i,j} z_j` defines a functorial action `kfj_jetAction A (kfj_jetAction B f) = kfj_jetAction (B A) f` (`kfj_jetAction_comp`) that preserves every homogeneous degree `d` (`kfj_jetAction_preserves_homog`). Every invertible pair `(A, Ainv) in GL(n, F_2)` therefore induces a degree-preserving ring automorphism of `J_2(n)`, making exterior annihilator spaces `Ann_r(omega) = { eta in J_2^(r) : eta * omega = 0 }` and Jacobian Fitting ranks `dim(span{ d_i omega * J_2^(r) })` exact `GL(n, F_2)` invariants.

---

## 2. Quadratic Derivative-Span Restricted `[2]`-Lie Stabilizer and Trace-Bilinear Cancellation

For any Boolean function `F` of algebraic degree `d = r + 2 >= 2`, define the quadratic derivative span
$$\mathcal{Q}_F := \mathrm{span}_{u_1, \dots, u_r \in \mathbb{F}_2^n}\big\{ D_{u_1} \cdots D_{u_r} F_d \big\} \subseteq \Lambda^2(\mathbb{F}_2^n)^*,$$
represented by `n x n` symmetric zero-diagonal `F_2` matrices (`kfj_quadSlice`, `kfj_inQuadDerivSpan`), and its linear Lie stabilizer
$$\mathfrak{stab}(\mathcal{Q}) := \left\{ B \in \mathbb{F}_2^{n \times n} \;\middle|\; \forall Q \in \mathcal{Q},\; \Delta_B(Q) := B^\top Q \oplus Q B \in \mathcal{Q} \right\}.$$

The module `PvPCore.KasamiFrobeniusJets` mechanizes five structural theorems:

1. **Affine-Scrambling Covariance (`kfj_quadDerivSpan_gl_covariant`, `kfj_quadDerivSpan_stabLie_gl_conjugate`):**
   For `F(z) = f(A z + b) + <c, z> + d_0` with `deg(f) <= r + 2`, the shift `b` and affine mask `(c, d_0)` drop out identically:
   $$Q \in \mathcal{Q}_F \iff A^{-\top} Q A^{-1} \in \mathcal{Q}_f, \qquad B \in \mathfrak{stab}(\mathcal{Q}_F) \iff A B A^{-1} \in \mathfrak{stab}(\mathcal{Q}_f).$$
2. **Restricted `[2]`-Lie Algebra Structure (`kfj_stabLie_add_closed`, `kfj_stabLie_bracket_closed`, `kfj_stabLie_sq_closed`):**
   For any XOR-closed subspace `P`, `stab(P)` is closed under addition and Lie commutator `[B_1, B_2] = B_1 B_2 + B_2 B_1` via the characteristic-2 representation identity `Delta_{[B_1, B_2]}(Q) = Delta_{B_2}(Delta_{B_1}(Q)) + Delta_{B_1}(Delta_{B_2}(Q))` (`kfj_quadLieAct_bracket`). Moreover, because the cross terms `B^T Q B + B^T Q B` cancel identically in characteristic `2`,
   $$\Delta_B(\Delta_B(Q)) = \Delta_{B^2}(Q) \qquad (\texttt{kfj\_quadLieAct\_sq}),$$
   so `B in stab(P) -> B^2 in stab(P)` unconditionally, certifying that `stab(P)` is a characteristic-2 restricted `[2]`-Lie algebra.
3. **Trace-Bilinear Multiplier Cancellation (`kfj_trace_bilinear_multiplier_cancellation`):**
   Over any characteristic-2 commutative ring `E` with ring endomorphism `sigma : E -> E` (a Frobenius power `x |-> x^{2^r}`) and `F_2`-linear trace `tau : E -> Bool`, the alternating trace-bilinear form `Q_gamma(x, y) := tau(gamma * (x * sigma(y) + sigma(x) * y))` satisfies
   $$Q_\gamma(\beta x, y) \oplus Q_\gamma(x, \beta y) = Q_{\gamma (\beta + \sigma(\beta))}(x, y) \qquad \forall \beta, \gamma, x, y \in E.$$
   Every complete cyclotomic trace family `W_r = { Q_gamma : gamma in F_{2^n} }` is therefore stabilized by the entire field multiplication algebra `E_{2^n} = { M_beta : beta in F_{2^n} }`.
4. **`F_4`-Even Idempotent Projection (`kfj_f4_even_projection_idempotent`, `kfj_f4_even_quadSpan_gl_covariant`, `kfj_trace_bilinear_even_shift_fixed`, `kfj_trace_bilinear_odd_shift_annihilated`):**
   Whenever `M` satisfies the `F_4` minimal polynomial `M^2 + M + I = 0`, the operator `Delta_M` is idempotent (`Delta_M^2 = Delta_M`), and the complementary projection
   $$\Pi_{\mathrm{even}}(M, Q) := Q \oplus \Delta_M(Q)$$
   maps `Q` idempotently into `ker(Delta_M)` while transforming covariantly under `GL(n, F_2)`. For `M = M_omega` (`omega in F_4 \ F_2`), every even Frobenius shift `r = 2j` satisfies `sigma(omega) = omega` (fixed by `Pi_even`), whereas every odd Frobenius shift `r = 2j + 1` satisfies `omega + sigma(omega) = 1` (annihilated by `Pi_even`).

---

## 3. Exact Cryptanalysis of Scrambled Kasami Bent Functions (Normal and Non-Weakly-Normal)

Consider any affine-scrambled and affine-modulated Kasami bent function on `n = 2m` bits (`gcd(k, n) = 1`, `lambda in F_{2^n}^* \ (F_{2^n}^*)^3`):
$$K(z) = \mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}\big(\lambda (A z \oplus b)^{2^{2k} - 2^k + 1}\big) \oplus \langle c, z \rangle \oplus d.$$
Earlier projective-spread attacks (`psap_ext_deriv_attack`) failed for `n >= 10` because `gcd(2^{2k} - 2^k + 1, 2^n - 1) = 3` yields only `F_4` symmetry in `der_ext(T)` (dimension `2 < m`), and because Canteaut, Daum, Dobbertin, and Leander (2006) proved that Kasami bent functions at `n = 14, k = 3` (`d = 57`, `lambda in F_4 \ F_2`) are non-weakly-normal (containing zero flat affine `7`-planes anywhere in `F_2^{14}`).

We resolve scrambled Kasami at two distinct levels, both bypassing normality completely:

### 3.1 Tier 1: Universal Deterministic Polynomial-Time 1-Query Extremal Break (All Even `n = 2m >= 4`, All `gcd(k, n) = 1`)

Because `k` is odd whenever `gcd(k, 2m) = 1`, we have `3 | (2^{2k} - 2^k + 1)`, so multiplication by `omega in F_4 \ F_2` is an exact linear symmetry of `f(x) = Tr(lambda x^{2^{2k} - 2^k + 1})` with `M_omega^2 + M_omega + I = 0`. Given only the opaque white-box ANF of `K` and oracle access to `G(w) = K_dual(w) + sigma`:

1. Extract `M_A = A^{-1} M_omega A` from `der_ext(T_K)` (`find_f4_element_in_algebra`).
2. Recover the exact secret affine origin `z_0 = A^{-1} b` via `recover_shift_from_symmetry_matrix(K, M_A)`.
3. By `sek_scalar_symmetry_shift_equation`, evaluating `v_i := K(z_0 + M_A e_i) + K(z_0 + e_i)` yields `v = (M_A^T + I) c`. Because `M_A^2 + M_A + I = 0` implies `(M_A^T + I)^{-1} = M_A^T`, we recover the exact secret affine mask and constant in `n + 1` evaluations of `K`:
   $$c = M_A^\top v, \qquad d = K(z_0) \oplus \langle c, z_0 \rangle.$$
4. Query `G` **once** at `w* = c`. By `sek_affine_scrambled_bent_dual`, the contragredient coordinate `A^{-T}(c + c)` vanishes identically, yielding `K_dual(c) = f_dual(0) + d`. Since `gcd(2^{2k} - 2^k + 1, 2^n - 1) = 3`, the cubic trace sum evaluates to `W_f(0) = (-1)^m 2^m` for every non-cube `lambda` (so `f_dual(0) = m mod 2`), giving
   $$\sigma = (m \bmod 2) \oplus d \oplus G(c).$$

The divisibility `3 | 2^{2k} - 2^k + 1` for odd `k` is mechanized as `kfj_three_dvd_kasami_exp`. The attacker-facing form of the break is `kfj_observable_f4_single_query_break`: its recovery maps `kfj_f4ObsMaskRec`, `kfj_f4ObsConstRec`, `kfj_f4ObsSignRec` read only `(F, G, M_A, z_0)` and the public constant `m mod 2`, and correctness is proved from hypotheses on those observables alone (`M_A^2 + M_A + I = 0`, the centered affine relation `F(z_0 + M_A u) + F(z_0 + u) = <c, M_A u + u>`, the anchor `F(z_0) = <c, z_0> + d`, and the oracle relation at `c`). The companion lemma `kfj_f4_secret_structure_observable` derives these hypotheses for `M_A = A^{-1} M A`, `z_0 = A^{-1} b` from the secret structure, and the secret-parametrized statement `kfj_f4_symmetry_single_query_break` (which builds `z_0` and `M_A` from `A^{-1}, M, A, b` in its statement) now factors through the two. This theorem is mechanized unconditionally in Lean 4 as `kfj_f4_symmetry_single_query_break` (together with the pre-affine primal recovery theorem `kfj_known_primal_up_to_affine_single_query_break`) and verified at 100 percent success in Rust (`test_kasami_universal_f4_single_query_break_n8_n10_n12_n14`) across `n = 8, 10, 12, 14` (including `n = 12, k = 5` and non-weakly-normal `n = 14, k = 3`).

### 3.2 Tier 2: Full White-Box Secret Key Recovery of `(A_hat, lambda_hat, b_hat, c, d)` for All Even `n >= 14` (`k = 3, d = 57`)

For degree-4 Kasami `x^{57} = x^1 x^8 x^{16} x^{32}`, the six pairs among `{0, 3, 4, 5}` produce Frobenius shifts `{1, 2, 3, 4, 5}`, with shifts `r = 3` and `r = 5` coupled by the same binary invariant `w_1 = u v^2 + u^2 v`:
$$\mathcal{Q}_K = W_1 \oplus W_2 \oplus W_4 \oplus W_{3,5}^{(\lambda)}, \qquad W_{3,5}^{(\lambda)} = \big\{ \big(Q^{(3)}_{\lambda w^2},\, Q^{(5)}_{\lambda w}\big) : w \in \mathbb{F}_{2^n} \big\}.$$
This yields exact closed-form dimensions `dim(Q_K) = 4n` (`40/45` at `n = 10`, `56/91` at `n = 14`, `64/120` at `n = 16`):

- **Unprojected Stabilizer `stab(Q_K)`:** Preserving the coupled ratio `gamma_3 / lambda = (gamma_5 / lambda)^2` under `M_beta` enforces `beta + beta^8 = (beta + beta^{32})^2`, i.e., `Q_3(F)(beta) = 0` where
  $$Q_3(F) = 1 + F + F^3 + F^6 = (F + 1)^3 (F^3 + F^2 + 1).$$
  Thus `dim(stab(Q_K)) = deg gcd(Q_3(F), F^n + 1)`:
  - `n = 10`: `dim = 2` (`F_4`).
  - `n = 14` (where `7 | 14`, so `(F^3 + F^2 + 1) | (F^{14} + 1)`): `dim(stab(Q_K)) = 5`, and its associative matrix algebra closure `F_2[stab(Q_K)]` has exact dimension `14`, recovering the full secret field `E_{2^{14}} = A^{-1} GF(2^{14}) A`.
  - `n = 16` (where `4 | 16` and `7` does not divide `16`): `dim(stab(Q_K)) = 3` (strictly exceeding `dim(der(T_K)) = 2`), generating `F_{16}` of dimension `4`.
- **Universal `F_4`-Projected Stabilizer `stab(Q_K^even)` (All Even `n >= 14`, Zero Divisibility Conditions):**
  Applying the idempotent projection `Q_K^even := Pi_even(M_A, Q_K)` annihilates the odd-shift block `W_1 + W_{3,5}^{(lambda)}` and isolates the pure uncoupled cyclotomic sum
  $$\mathcal{Q}_K^{\mathrm{even}} = W_2 \oplus W_4 \qquad (\dim = 2n).$$
  For every even `n >= 14`, `n / 2 >= 7 > 4`, so `W_6` lies outside `Q_K^even` inside `Lambda^2(F_2^n)^{even}`. Consequently, `stab(Q_K^even)` equals the exact `n`-dimensional secret field `E_{2^n} = A^{-1} GF(2^n) A` on the nose (`dim = 14` at `n = 14`, `dim = 16` at `n = 16`).
- **Canonical Field Isomorphism and Linear Regression:**
  Extracting a root `T in E_{2^n}` of the fixed primitive polynomial `p_n(X)` via Cantor-Zassenhaus trace splitting over `F_2[G][Y]` (`find_primitive_root_in_matrix_field`) constructs `A_hat in GL(n, F_2)` sending `T^r e_0 |-> alpha^r`, so that `A z = x_0 * A_hat(z)^{2^j}` for some secret `x_0 in F_{2^n}^*` and Frobenius exponent `j`. Because `Tr` is Frobenius-invariant, both `x_0` and `j` collapse into a single linear unknown `lambda_hat = (lambda x_0^{57})^{2^{-j}}`, recovered via an `n`-variable `GF(2)` linear system. In `test_kasami_non_normal_n14_and_n16_full_key_recovery_via_q_even_stabilizer`, the reconstructed formula matches the opaque scrambled Kasami function identically on all `16,384` inputs at `n = 14` (both `lambda in F_4 \ F_2` non-weakly-normal and random non-cube) and at `n = 16`.

### 3.3 Symbolic Instances at `n = 20, 22` Without Any `2^n` Object

The truth-table generator `ScrambledKasamiWideInstance::generate` builds `K` and its dual by a `2^n` Moebius transform and FWHT, so it stops at `n = 16`. `generate_symbolic_k3` instead writes `u(z) = A z + b = b + sum_i z_i a_i` and expands
$$u^{57} = u \cdot u^{2^3} \cdot u^{2^4} \cdot u^{2^5}, \qquad u^{2^s} = b^{2^s} + \sum_i z_i a_i^{2^s},$$
as a product of four `(n + 1)`-term affine `GF(2^n)`-valued forms with `z_i^2 = z_i`; the ANF coefficient of `z^S` is `Tr(lambda * coeff_S)` (`affine_power_trace_anf`). This costs `O(n^5)` field multiplications and `O(n^4)` memory. It draws the key in the same order as `generate`, and `test_symbolic_k3_generator_matches_truth_table_n10_n14` checks that the two constructors return identical ANFs at `n = 10, 14` in both `lambda` modes. Since `gcd(3, n) = 1` is needed for `x^57` to be bent, the symbolic generator accepts `n in {10, 14, 16, 20, 22}`; `kasami_primitive_poly` additionally covers `n = 18, 24`, and every entry is checked primitive in code (`gf2_poly_is_primitive`: order of `x` equals `2^n - 1`, via the prime factors of `2^n - 1`).

The dual oracle of a symbolic instance answers only at `w = c`, with the closed form `G(c) = (m mod 2) + d + sigma` from Section 3.1; this closed form is cross-checked against the FWHT dual table at `n = 10, 14`, and the `n = 20, 22` test asserts inside the oracle closure that the attack queries nothing else.

All attack-side routines are now free of `2^n` allocations and loops: top-degree monomial membership uses a sorted list of the degree-`d` monomials with binary search (`O(log |F|)`), the `J_2` Fitting-rank code indexes fixed-weight masks by binary search in a sorted list of the `C(n, w)` masks, and the GF(2) elimination rows are 640 bits wide (`n^2 + 1 <= 640`, i.e. `n <= 25`).

Measured by `test_symbolic_kasami_full_key_recovery_n20_n22` (release build, Apple laptop, single thread):

| `n` | `lambda` | `|F|` | `dim(Q_K)` | `dim(stab(Q_K))` | `dim(Q_K^even)` | `dim(stab(Q_K^even))` | generate | full key recovery |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | random non-cube | 3126 | 80 | 3 | 40 | **20** | 7 ms | 59 ms |
| 22 | `omega in F_4 \ F_2` (non-weakly-normal class, `m = 11`) | 4544 | 88 | 2 | 44 | **22** | 8 ms | 87 ms |
| 22 | random non-cube | 4539 | 88 | 2 | 44 | **22** | 7 ms | 84 ms |

The unprojected dimensions match `deg gcd(Q_3(F), F^n + 1)` (`F^{20} + 1 = (F^5 + 1)^4` contains `(F + 1)^3` but not `F^3 + F^2 + 1`; `F^{22} + 1 = (F^{11} + 1)^2` contains only `(F + 1)^2`). Each run uses exactly one query, at `w = c`, recovers `(sigma, z_0, c, d)` exactly, and the reconstructed key equals `K` both on 512 random inputs and as a symbolic ANF (`reconstructed_anf() == f_anf`).

---

## 4. Multi-Monomial and Hyperoval Escape Frontier

Measured by `cargo test --release --test test_kasami_jet_crypt -- --nocapture`:

| Family | `n` | `deg` | `dim(V_2)` | `dim(der_ext)` | `dim(Q_F)` | `dim(stab(Q_F))` | `dim(stab(Q_F^even))` | `J_2` `Fit_2` codim (`stab`) | 1-query break | Full key |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :---: | :---: | :---: |
| Dillon `PS_ap` | 10 | 5 | 0 | 5 | 45/45 | 100 | - | 10 (`ann_2 = 5`) | yes | - |
| Kasami (`k = 3, d = 57`) | 10 | 4 | 0 | 2 | 40/45 | 2 | 50 | 12 (2) | **yes** (`F_4`) | no |
| Kasami (`k = 5, d = 993`) | 12 | 6 | 0 | 2 | 66/66 | 144 | - | - | **yes** (`F_4`) | no |
| Kasami non-normal (`k = 3`) | 14 | 4 | 0 | 5 | 56/91 | 5 | **14** | - | **yes** (`F_4`) | **yes** |
| Kasami (`k = 3, d = 57`) | 16 | 4 | 0 | 3 | 64/120 | 3 | **16** | - | **yes** (`F_4`) | **yes** |
| Dobbertin Niho (`s = 3, d = 94`) | 10 | 5 | 0 | 2 | 45/45 | 100 | - | 0 (100) | **yes** (nilp. `ker(N)`) | no |
| Dobbertin Niho (`s = 1/6, d = 694`) | 12 | 6 | 0 | 4 | 66/66 | 144 | - | - | field `der_ext` | no |
| **Payne Hyperoval `H`-class** | **10** | **5** | **0** | **1** | **45/45** | **100** | **-** | **10 (1)** | **no (escapes)** | **no** |
| **Payne Hyperoval `H`-class** | **14** | **7** | **0** | **1** | **91/91** | **196** | **-** | **-** | **no (escapes)** | **no** |
| Random deg-5 reference | 10 | 5 | 0 | 1 | 45/45 | 100 | - | 0 (100) | - | - |

### Structural Conclusions on the Surviving Frontier

1. **Why Dobbertin Binomial Niho Still Leaks:**
   Although Dobbertin binomial Niho bent functions (`n = 10, s = 3, d = 94` and `n = 12, s = 1/6, d = 694`) saturate `Q_F = Lambda^2(F_2^n)^*` and match generic random degree-5 `J_2` Fitting ranks (`codim = 0` at `n = 10`), their single high-degree Niho monomial still leaks algebraic symmetries in `der_ext(T)`: at `n = 10`, `der_ext(T)` contains a rank-5 nilpotent Frobenius involution `N` (`N^2 = 0`) whose kernel `ker(N) = A^{-1}(c F_{2^5})` is an exact flat 5-subspace (recovering the affine coset and breaking `sigma` in 1 query), and at `n = 12`, `der_ext(T)` contains a 4-dimensional commutative field subspace.
2. **Payne Hyperoval `H`-Class Bent Functions as the Surviving Constructive Frontier:**
   For odd `m >= 5` (`n = 2m in {10, 14, ...}`), the affine-scrambled Payne hyperoval `H`-class bent function
   $$F(z) = \mathrm{Tr}_m\left(x \cdot \left((y x^{-1})^{1/6} + (y x^{-1})^{1/2} + (y x^{-1})^{5/6}\right)\right) \oplus \langle c, z \rangle \oplus d$$
   combines three distinct rational exponents in the o-polynomial `H(r)`, breaking both diagonal `F_{2^m}^*` scaling and subfield Frobenius involutions. Across `n = 10` and `n = 14`, it simultaneously achieves maximum algebraic degree `m`, `dim(V_2) = dim(V_top) = 0`, trivial extended derivations `dim(der_ext(T)) = 1` (`span{I}`), full quadratic derivative saturation `dim(Q_F) = C(n, 2)` (trivial `stab(Q_F) = gl(n, F_2)`), and zero exterior annihilators `ann_1 = ann_2 = 0`.
3. **Distinguishability vs. Key-Recovery Gap in `J_2`:**
   At `n = 10`, the degree-6 Jacobian Fitting subspace `span{ d_i omega * J_2^(2) }` of Payne `H`-class has rank `200/210` (`codim = 10`), distinguishing scrambled Payne from a random degree-5 polynomial (`210/210`, `codim = 0`) because `f(zeta x, zeta y) = Tr_m(zeta x H(y/x))` remains `F_2`-linear along lines through the origin. Yet even the Lie stabilizer of this codimension-10 `J_2^(6)` Fitting subspace collapses to trivial dimension `1` (`span{I}`). Scrambled Payne `H`-class therefore cleanly separates white-box `J_2` distinguishability from all current Lie-stabilizer recovery attacks.

---

## 5. Complexity Model: What "White-Box" Means at Each Degree

All attacks above take the expanded ANF `F` (a list of monomials) as input. The input length `S = |F|` depends on the degree `deg K`, and this decides what a "polynomial-time" claim means.

1. **Constant degree (`deg = O(1)`).** Degree-4 Kasami (`k = 3`, `d = 57`, binary weight `4` for every even `n >= 10`, including the non-weakly-normal classes at `n = 14, 22, ...`) has `S <= sum_{j <= 4} C(n, j) = O(n^4)`. Here the white-box instance is genuinely `poly(n)`-size, and so is the attack: `der_ext` row construction is `O(C(n, 4) * n * log S)`, elimination is `O(C(n, 4) * n^4 / 64)` word operations, and the remaining steps (shift recovery, `Q_K`, `stab(Q_K^even)`, the field isomorphism, the `lambda_hat` system) are polynomial in `n` and `S`. Section 3.3 runs it at `n = 22` with no `2^n` object anywhere. Among the families studied in this repository it was the remaining constant-degree expanded-ANF bent family without a `poly(n)` break (we have not surveyed the literature for others); the same statement holds for Kasami with any fixed odd `k` (degree `k + 1`, `S = O(n^{k + 1})`), though only `k = 3` has the Tier-2 analysis.
2. **Degree `n / 2` (`PS_ap`, high-`k` Kasami with `k + 1 ~ n / 2`, Dobbertin Niho, Payne `H`-class hyperovals).** A dense expanded ANF of degree `m = n / 2` has `S = Theta(C(n, n/2)) = Theta(2^n / sqrt(n))`. On such input, a fast Moebius transform followed by an FWHT computes `W_F(0)` in `O(n 2^n) = O~(S)` time, quasilinear in the input length, and one query `G(0)` then gives `sigma`. So for these families the expanded-ANF model is trivially broken, and the `der_ext(T)`, `stab(Q_F)`, and `J_2` results of Section 4 should not be read as attacks that beat the input length. What they do measure is which algebraic symmetries of the top-degree jet `F_m` survive scrambling: once `F_m` is known, `PS_ap` and Dobbertin leak `der_ext` symmetries that locate an affine `m`-plane with `O(2^{n/2}) = O(sqrt(S))` ANF evaluations instead of an FWHT, whereas Payne `H`-class has `der_ext = span{I}` and `stab(Q_F) = gl(n, F_2)` while its `J_2^(6)` Fitting rank (`200/210` at `n = 10`) still distinguishes it from random degree-`m` polynomials.
3. **The open model for degree `n / 2`.** A nontrivial `poly(n)`-size white-box instance of a degree-`n/2` bent family must be an opaque Boolean circuit `C_F in P/poly`, not an expanded ANF. In that model, even extracting the top-degree homogeneous form `F_m` from `C_F` is not known to be possible in `poly(n)` time, so none of the Section 4 invariants is known to be computable. The `poly(n)` claims of this note are therefore confined to item 1.
