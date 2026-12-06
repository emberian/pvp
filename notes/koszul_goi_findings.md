# $\mathbb{Z}_2$-Graded Fermionic Super-Algebra, Superselection `FinGoI`, 4-Majorana Braiding, and the Matchgate Pfaffian Crossing Obstruction

**Module:** `lean/PvPCore/KoszulGoI.lean` (1,285 lines)  
**Axiom Footprint:** `[propext, Quot.sound]` (100% `Classical.choice`-free, zero `sorryAx`, zero `Lean.ofReduceBool`)  
**Verify:** `cd lean && lake env lean PvPCore/KoszulGoI.lean`

---

## 1. Executive Summary

`PvPCore/KoszulGoI.lean` establishes a reusable, constructively mechanized foundation for $\mathbb{Z}_2$-graded fermionic monoidal algebra, fermion-parity superselection in Finitary Geometry of Interaction (`FinGoI`), 4-Majorana Clifford/Ising-anyon braiding, and the 1D planar matchgate Wick/Pfaffian polynomial invariant versus 2D ungraded crossings (`SWAP` and `CZ`).

Four structural insights anchor the formalization:

1. **Ring-Universal $\mathbb{Z}_2$ Grading vs. 2-Torsion-Free Parity Involution**:  
   Defining `IsEvenMat π A` directly by entrywise support (`∀ i j, π i ≠ π j → A i j = 0`) makes super-composition, supertrace vanishing $\mathrm{STr}([A, B]_s) = 0$, Koszul Yang-Baxter braiding, GoI superselection closure, and matchgate Pfaffian vanishing hold unconditionally over **every** `CommRingOps R` (including characteristic $2$, where $+1 = -1$ collapses `parityDiag π` to $I_m$). Over any 2-torsion-free ring (`∀ x, x + x = 0 → x = 0`) and in particular every `LinearOrderedCommRing R` (`Int`, `DyadicQ`, `ZPhi`), entrywise grading is proved equivalent to commuting or anticommuting with $P = \mathrm{diag}((-1)^{\pi(i)})$ (`isEvenMat_iff_comm_parityDiag`, `isOddMat_iff_anticomm_parityDiag`).

2. **Jordan-Wigner Strings Are Not Ad-Hoc — They Are `koszulTensor`**:  
   Equipping the single-fermion Fock space $\{|0\rangle, |1\rangle\}$ (`Fin 2`) with `singleModeParity = [false, true]` and defining the Koszul graded operator tensor product
   $$(A \otimes_s B)_{(i, j), (i', j')} = (-1)^{\deg(B) \wedge \pi_1(i')} A_{i, i'} B_{j, j'},$$
   automatically inserts the Jordan-Wigner $Z$-string whenever $\deg(B) = 1$:
   $$\gamma_0 = X \otimes_s I_2 = X \otimes I_2, \quad \gamma_1 = Y \otimes_s I_2 = Y \otimes I_2, \quad \gamma_2 = I_2 \otimes_s X = Z \otimes X, \quad \gamma_3 = I_2 \otimes_s Y = Z \otimes Y.$$
   Cross-mode Clifford anticommutation $\{\gamma_0, \gamma_2\} = \{\gamma_0, \gamma_3\} = \{\gamma_1, \gamma_2\} = \{\gamma_1, \gamma_3\} = 0$ is then an immediate specialization of the general monoidal theorem `koszulTensor_distant_odd_anticommute` stating that spatially separated odd operators anticommute on any $\mathbb{Z}_2$-graded tensor product.

3. **Fermion-Parity Superselection Cannot Be Broken by Causal `FinGoI` Feedback**:  
   Every parity-even unitary or matrix conduct $U \in M_{d+e}(R)$ and parity-even internal oracle $A \in M_d(R)$ decomposes into homogeneous diagonal/off-diagonal parity blocks (`isEvenMat_block_iff`), and every single-wire contraction (`contractWire0`, `contractWire0Loop`) as well as multi-wire Neumann/Schur-complement execution (`execGoIR`, `execGoI` over `Dyadic` modulo `≈`) preserves `IsEvenMat` at every loop horizon $K \in \mathbb{N}$. Feedback loops can amplify interference within even and odd sectors independently, but can never mix even and odd fermion-number sectors.

4. **Why 1D Planar Matchgates & Majorana Vortex Braids Collapse to Pfaffians While 2D Bosonic Crossings Escape to `BQP`**:  
   On the 2-mode Fock space $\{|00\rangle, |01\rangle, |10\rangle, |11\rangle\}$ with parity `fockParity2 = [false, true, true, false]`, parity-even $4 \times 4$ matrices split into $G(A, B)$ acting as $A \in M_2(R)$ on $\{|00\rangle, |11\rangle\}$ and $B \in M_2(R)$ on $\{|01\rangle, |10\rangle\}$. Planar 1D matchgates satisfy the quadratic Wick/Pfaffian constraint
   $$\det(A) - \det(B) = M_{00} M_{33} - M_{03} M_{30} - (M_{11} M_{22} - M_{12} M_{21}) = 0,$$
   forming a multiplicatively closed subgroup (`matchgate_group_closure`).
   - Every 2-Majorana Ising-anyon braid gate $B_{ab} = \frac{I_4 + \gamma_a \gamma_b}{\sqrt{2}}$ ($a \ne b$) over `Gauss DyadicQ` ($\mathbb{Z}[1/\sqrt{2}, i]$) is unitary (`majoranaBraid_unitary`), satisfies Ivanov's exchange law $B_{ab}\gamma_a B_{ab}^\dagger = -\gamma_b$, $B_{ab}\gamma_b B_{ab}^\dagger = \gamma_a$ (`majoranaBraid_ivanov_exchange`) and the Artin braid relation $B_{ab} B_{bc} B_{ab} = B_{bc} B_{ab} B_{bc}$ (`majoranaBraid_artin`), **and lies strictly inside `IsMatchgate`** (`majoranaBraid_isMatchgate`)—certifying algebraically why Majorana vortex braiding alone is classically simulable via Gaussian/Clifford Pfaffians.
   - Likewise, the **Koszul fermionic swap** $\mathrm{fSWAP} = \mathrm{diag}(1, \text{swap}, -1)$ has $\det(A) = -1 = \det(B)$, so **`fSWAP` is an exact free-fermion matchgate** (`fswap_is_matchgate`) that conjugates linear 1-Majorana operators to linear 1-Majorana operators ($\mathrm{fSWAP}\,\gamma_0\,\mathrm{fSWAP} = \gamma_2$).
   - By contrast, the **ungraded bosonic `SWAP`** has $\det(A) = +1 \ne -1 = \det(B)$ (Wick/Pfaffian defect $+2$) and **`CZ = SWAP · fSWAP`** has $\det(A) = -1 \ne +1 = \det(B)$ (Wick/Pfaffian defect $-2$), violating `IsMatchgate` over every `LinearOrderedCommRing` (`bosonic_swap_breaks_matchgate`). Microscopically, conjugating $\gamma_0$ by bosonic `SWAP` shatters a linear 1-Majorana mode into a **cubic 3-Majorana** non-Gaussian operator (`fswap_linear_vs_bosonic_swap_cubic_majorana`):
     $$\mathrm{SWAP}\,\gamma_0\,\mathrm{SWAP} = -i\,\gamma_0 \gamma_1 \gamma_2,$$
     injecting quartic fermionic interactions ($\exp(\theta \gamma_0 \gamma_1 \gamma_2 \gamma_3)$) that lift planar matchgates to universal `BQP`.

---

## 2. Pillar-by-Pillar Mathematical Architecture

### Pillar 1: $\mathbb{Z}_2$-Graded Super-Algebra & Supertrace Vanishing

For any grading $\pi : \mathrm{Fin}\,m \to \mathrm{Bool}$ (`false` = even, `true` = odd) and `CommRingOps R`:
- `IsHomogHom π1 π2 deg A` unifies rectangular parity-even ($\deg = \mathrm{false}$) and parity-odd ($\deg = \mathrm{true}$) morphisms via $\pi_1(i) \oplus \pi_2(j) = \deg$, yielding a single graded composition law `IsHomogHom.mul`:
  $$\deg(A) = d_1,\; \deg(B) = d_2 \implies \deg(A B) = d_1 \oplus d_2.$$
  Specializing gives `IsEvenMat.mul_even`, `IsOddMat.mul_odd_is_even`, `IsEvenMat.mul_odd_is_odd`, and `IsOddMat.mul_even_is_odd`.
- **Supertrace & Supercommutator**:
  $$\mathrm{STr}_\pi(A) = \sum_{i \in \mathrm{Fin}\,m} (-1)^{\pi(i)} A_{i,i}, \qquad [A, B]_s = \begin{cases} A B + B A & \text{if } \deg(A) = \deg(B) = 1, \\ A B - B A & \text{otherwise.} \end{cases}$$
  In `superTrace_odd_anticomm_zero`, when $A$ is odd, every nonzero summand $A_{i,j} B_{j,i}$ satisfies $\pi(i) \ne \pi(j)$, hence $(-1)^{\pi(i)} = -(-1)^{\pi(j)}$ (`paritySign_ne`), giving $\mathrm{STr}_\pi(A B) = -\mathrm{STr}_\pi(B A)$ and $\mathrm{STr}_\pi(A B + B A) = 0$ over **any** commutative ring $R$. By contrast, `fermion_create_annihil_superTrace_witness` exhibits single-mode creation/annihilation matrices $c, c^\dagger \in M_2(\mathbb{Z})$ where the ungraded commutator has $\mathrm{STr}([c, c^\dagger]) = 2 \ne 0$ while $\mathrm{STr}(\{c, c^\dagger\}) = 0$.

### Pillar 2: Symmetric Monoidal Koszul Braiding & Yang-Baxter

- **Hypothesis-Free Tensor Indexing**: Observing that any inhabitant `idx : Fin (m1 * m2)` constructively witnesses $0 < m_2$ (since $m_2 = 0 \implies m_1 \cdot 0 = 0$), `splitFinProd : Fin (m1 * m2) → Fin m1 × Fin m2` inverts `Catalytic.encodePair` without requiring external `0 < m2` positivity hypotheses. Left-associated triples `encodeTriple i j k := encodePair (encodePair (i, j), k)` represent $V_1 \otimes V_2 \otimes V_3$ on `Fin (m1 * m2 * m3)` without associativity index casts.
- **Signed Monomial Combinator (`signedMapMat`)**: Defining `(signedMapMat f sgn)_{r, c} = [r = f(c)] \cdot \mathrm{sgn}(c)` yields one-step monomial matrix multiplication `matMul_signedMapMat`:
  $$(\mathrm{signedMapMat}\,f\,s_1)(\mathrm{signedMapMat}\,g\,s_2) = \mathrm{signedMapMat}\,(f \circ g)\,(\lambda c.\, s_1(g(c))\,s_2(c)).$$
  Both the colored/heterogeneous Yang-Baxter identity `koszulSwap_yang_baxter_hetero` on $V_1 \otimes V_2 \otimes V_3$ and the homogeneous braid identity `koszulSwap_yang_baxter` reduce to pure Boolean truth-table identities over $(\pi_1(i), \pi_2(j), \pi_3(k)) \in \mathrm{Bool}^3$:
  $$(\pi_1 \wedge \pi_2) \oplus (\pi_1 \wedge \pi_3) \oplus (\pi_2 \wedge \pi_3) = (\pi_2 \wedge \pi_3) \oplus (\pi_1 \wedge \pi_3) \oplus (\pi_1 \wedge \pi_2).$$

### Pillar 3: Fermion-Parity Superselection Under `FinGoI` Feedback

- **Single-Wire Contraction**: For $U \in M_{k+1}(R)$ even under $\pi : \mathrm{Fin}(k+1) \to \mathrm{Bool}$, every feedback path $U_{i+1, 0} \cdot u_{\mathrm{inv}} \cdot U_{0, j+1}$ across wire $0$ vanishes whenever $\pi(i+1) \ne \pi(j+1)$, because either $\pi(i+1) \ne \pi(0)$ (killing $U_{i+1, 0}$) or $\pi(0) \ne \pi(j+1)$ (killing $U_{0, j+1}$). This proves both `contractWire0_preserves_even` ($U_{0,0} = 0$) and `contractWire0Loop_preserves_even` (general invertible $1 - U_{0,0}$).
- **Multi-Wire Neumann Execution**: `isEvenMat_block_iff` characterizes `IsEvenMat π U` on $\mathrm{Fin}(d + e)$ via four rectangular homogeneity conditions on `block11 U`, `block12 U`, `block21 U`, `block22 U`, from which `neumannSumR_preserves_even` and `execGoIR_preserves_even` follow for all $K \in \mathbb{N}$, and `execGoI_preserves_even` lifts the theorem to concrete `Dyadic` conducts via the quotient homomorphism `DyadicQ.matMk`.

### Pillar 4: `Gauss R`, 4-Majorana Clifford Braiding, & Matchgate Crossing Defect

- **Why `Gauss R` ($R[i]$) Is Essential for Euclidean 4-Majorana Hermitian Generators**:  
  By real Clifford periodicity, $Cl_{3,1}(\mathbb{R}) \cong M_4(\mathbb{R})$ admits at most **three** real $4 \times 4$ Majorana matrices squaring to $+I_4$ (`X ⊗ I`, `Z ⊗ I`, `J ⊗ J` with $J = \bigl(\begin{smallmatrix}0 & -1\\1 & 0\end{smallmatrix}\bigr)$), while any fourth anticommuting $4 \times 4$ real matrix (`J ⊗ X` or `J ⊗ Z`) squares to $-I_4$; conversely $Cl_{4,0}(\mathbb{R}) \cong \mathbb{H}(2)$ requires $8 \times 8$ real matrices. Working over the polymorphic Gaussian ring extension `Gauss R` ($a + b i$ with $i^2 = -1$, inheriting `CommRingOps (Gauss R)` from any `CommRingOps R`) realizes all four Hermitian Euclidean Majoranas $\{\gamma_0, \gamma_1, \gamma_2, \gamma_3\} \subset M_4(\mathrm{Gauss}\,R)$ with $\gamma_a^2 = +I_4$, $\gamma_a^\dagger = \gamma_a$, $\{\gamma_a, \gamma_b\} = 2\delta_{ab} I_4$, chiral parity $-\gamma_0\gamma_1\gamma_2\gamma_3 = Z \otimes Z$, 4-Majorana logical qubit Paulis $Z_L = -i\gamma_0\gamma_1$, $X_L = -i\gamma_1\gamma_2$ on $\{|00\rangle, |11\rangle\}$, and exact unitary vortex braid gates $B_{ab} = \frac{I_4 + \gamma_a \gamma_b}{\sqrt{2}} \in U(4, \mathrm{Gauss}\,\mathrm{DyadicQ})$.
- **Algebraic Clifford Braiding**: Rather than brute-forcing $4 \times 4$ sextic matrix entries over quotient rings, `clifford_braid_core_identity` proves over **any** dimension $n$ and **any** `CommRingOps S` that whenever $A^2 = B^2 = -I_n$ and $B A = -A B$,
  $$(I_n + A)(I_n + B)(I_n + A) = 2(A + B) = (I_n + B)(I_n + A)(I_n + B).$$
  Applying this to $A = \gamma_a \gamma_b$ and $B = \gamma_b \gamma_c$ ($a, b, c$ distinct) yields `majoranaBraid_artin` immediately.

---

## 3. Summary of Verified Theorems in `PvPCore/KoszulGoI.lean`

| Pillar | Theorem Name | Statement Summary | Ring Generality |
| :--- | :--- | :--- | :--- |
| **1. Super-Algebra** | `isEvenMat_iff_comm_parityDiag` | $\mathrm{IsEvenMat}\,\pi\,A \iff P A = A P$ | `LinearOrderedCommRing R` (+ `noTwoTorsion`) |
| | `isOddMat_iff_anticomm_parityDiag` | $\mathrm{IsOddMat}\,\pi\,A \iff P A = -A P$ | `LinearOrderedCommRing R` (+ `noTwoTorsion`) |
| | `IsHomogHom.mul` | $\deg(A B) = \deg(A) \oplus \deg(B)$ (`mul_even`, `mul_odd_is_even`, `mul_odd_is_odd`) | Any `CommRingOps R` |
| | `superTrace_even_comm_zero` | $\mathrm{STr}_\pi(A B - B A) = 0$ when $A$ or $B$ is even | Any `CommRingOps R` |
| | `superTrace_odd_anticomm_zero` | $\mathrm{STr}_\pi(A B + B A) = 0$ when both $A, B$ are odd | Any `CommRingOps R` |
| | `superTrace_superComm_zero` | $\mathrm{STr}_\pi([A, B]_s) = 0$ for all $\mathbb{Z}_2$-homogeneous $A, B$ | Any `CommRingOps R` |
| **2. Koszul Braiding** | `koszulTensor_interchange` | $(A_1 \otimes_s B_1)(A_2 \otimes_s B_2) = (-1)^{\deg B_1 \wedge \deg A_2}(A_1 A_2 \otimes_s B_1 B_2)$ | Any `CommRingOps R` |
| | `koszulTensor_distant_exchange` | $(A_1 \otimes_s I)(I \otimes_s B_2) = (-1)^{\deg A_1 \wedge \deg B_2}(I \otimes_s B_2)(A_1 \otimes_s I)$ | Any `CommRingOps R` |
| | `koszulTensor_distant_odd_anticommute` | $\{(A_1 \otimes_s I),\, (I \otimes_s B_2)\} = 0$ for odd $A_1$ and odd-indexed $B_2$ | Any `CommRingOps R` |
| | `koszulSwap_involutive` / `_orthogonal` / `_even` | $S_{21} S_{12} = I$, $S_{12}^T S_{12} = I$, and $S_{12}$ preserves `tensorParity` | Any `CommRingOps R` |
| | `koszulSwap_yang_baxter` (`_hetero`, `_hexagon`) | $(S_{12} \otimes I)(I \otimes S_{23})(S_{12} \otimes I) = (I \otimes S_{23})(S_{12} \otimes I)(I \otimes S_{23})$ | Any `CommRingOps R` |
| **3. Superselection GoI** | `contractWire0_preserves_even` | Causal single-wire GoI contraction preserves `IsEvenMat` | Any `CommRingOps R` |
| | `contractWire0Loop_preserves_even` | Nonzero self-loop Redheffer contraction preserves `IsEvenMat` | Any `CommRingOps R` |
| | `execGoIR_preserves_even` / `execGoI_preserves_even` | Multi-wire Neumann GoI execution preserves `IsEvenMat` for all $K \in \mathbb{N}$ | Any `CommRingOps R` / `Dyadic` |
| **4. Majorana & Matchgates** | `majorana4_clifford_anticomm` / `_hermitian` / `_odd` | $\{\gamma_a, \gamma_b\} = 2\delta_{ab} I_4$, $\gamma_a^\dagger = \gamma_a$, $\mathrm{IsOddMat}\,\gamma_a$ | `Gauss R` (`CommRingOps R`) |
| | `majorana4_chiral_parity` | $-\gamma_0\gamma_1\gamma_2\gamma_3 = \mathrm{parityDiag}\,\mathrm{fockParity2} = \mathrm{diag}(1,-1,-1,1)$ | `Gauss R` (`CommRingOps R`) |
| | `majoranaBraid_unitary` / `_ivanov_exchange` / `_artin` | $B_{ab} = (I_4 + \gamma_a\gamma_b)/\sqrt{2}$ is unitary, exchanges Majoranas, satisfies Artin braid | `Gauss DyadicQ` |
| | `matchgate_pfaffian_identity` / `_group_closure` | $\mathrm{IsMatchgate}\,M \iff \mathrm{IsEvenMat}\,M \wedge \mathrm{wickPfaffianDefect}\,M = 0$; closed under $\cdot$ | Any `CommRingOps R` |
| | `majoranaBraid_isMatchgate` | Every 2-Majorana braid gate $B_{ab}$ ($a \ne b$) lies in `IsMatchgate` | `Gauss DyadicQ` |
| | `fswap_is_matchgate` | $\mathrm{fSWAP}$ has $\det A = \det B = -1$ and lies in `IsMatchgate` | Any `CommRingOps R` |
| | `bosonic_swap_breaks_matchgate` | Bosonic `SWAP` (defect $+2$) and `CZ = SWAP · fSWAP` (defect $-2$) $\notin \mathrm{IsMatchgate}$ | `LinearOrderedCommRing R` |
| | `fswap_linear_vs_bosonic_swap_cubic_majorana` | $\mathrm{fSWAP}\,\gamma_0\,\mathrm{fSWAP} = \gamma_2$ vs. $\mathrm{SWAP}\,\gamma_0\,\mathrm{SWAP} = -i\gamma_0\gamma_1\gamma_2$ | `Gauss Int` |

---

## 4. Axiom Audit Ready for `PvPCore/AxiomAudit.lean`

Every theorem above was audited via `#print axioms` and verified to depend solely on `[propext]` or `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`):

```lean
#print axioms PvPCore.isEvenMat_iff_comm_parityDiag
#print axioms PvPCore.isOddMat_iff_anticomm_parityDiag
#print axioms PvPCore.IsEvenMat.mul_even
#print axioms PvPCore.IsOddMat.mul_odd_is_even
#print axioms PvPCore.IsEvenMat.mul_odd_is_odd
#print axioms PvPCore.superTrace_even_comm_zero
#print axioms PvPCore.superTrace_odd_anticomm_zero
#print axioms PvPCore.superTrace_superComm_zero
#print axioms PvPCore.koszulTensor_interchange
#print axioms PvPCore.koszulTensor_distant_exchange
#print axioms PvPCore.koszulTensor_distant_odd_anticommute
#print axioms PvPCore.koszulSwap_involutive
#print axioms PvPCore.koszulSwap_orthogonal
#print axioms PvPCore.koszulSwap_even
#print axioms PvPCore.koszulSwap_yang_baxter
#print axioms PvPCore.contractWire0_preserves_even
#print axioms PvPCore.contractWire0Loop_preserves_even
#print axioms PvPCore.execGoIR_preserves_even
#print axioms PvPCore.execGoI_preserves_even
#print axioms PvPCore.majorana4_clifford_anticomm
#print axioms PvPCore.majorana4_hermitian
#print axioms PvPCore.majorana4_chiral_parity
#print axioms PvPCore.majoranaBraid_unitary
#print axioms PvPCore.majoranaBraid_ivanov_exchange
#print axioms PvPCore.majoranaBraid_artin
#print axioms PvPCore.majoranaBraid_isMatchgate
#print axioms PvPCore.matchgate_pfaffian_identity
#print axioms PvPCore.matchgate_group_closure
#print axioms PvPCore.matchgate_wick_pfaffian_zero
#print axioms PvPCore.fswap_is_matchgate
#print axioms PvPCore.bosonic_swap_mul_fswap_eq_cz
#print axioms PvPCore.bosonic_swap_breaks_matchgate
#print axioms PvPCore.fswap_linear_vs_bosonic_swap_cubic_majorana
```
