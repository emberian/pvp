#set document(
  title: "Quantum Catalytic Space, Permuted Forrelation, & 3+1D Physical Complexity",
  author: "Ember Arlynx",
)

#set page(
  width: 26in,
  height: 16.5in,
  margin: (x: 0.44in, y: 0.40in),
  fill: rgb("#f8fafc"),
)

#set text(
  font: ("Helvetica Neue", "Helvetica"),
  size: 13pt,
  fill: rgb("#0f172a"),
)

#set par(leading: 0.46em, justify: false)

#let navy = rgb("#0f172a")
#let slate = rgb("#334155")
#let muted = rgb("#64748b")
#let border = rgb("#cbd5e1")
#let cardbg = rgb("#ffffff")
#let emerald = rgb("#047857")
#let emeraldbg = rgb("#ecfdf5")
#let blue = rgb("#1d4ed8")
#let bluebg = rgb("#eff6ff")
#let amber = rgb("#b45309")
#let amberbg = rgb("#fffbeb")
#let crimson = rgb("#be123c")
#let crimsonbg = rgb("#fff1f2")
#let violet = rgb("#6d28d9")
#let violetbg = rgb("#f5f3ff")

#let badge(label, fg, bg) = box(
  fill: bg,
  stroke: 0.85pt + fg.lighten(42%),
  radius: 4pt,
  inset: (x: 6.5pt, y: 2.5pt),
  baseline: 15%,
  text(size: 10.5pt, weight: "bold", fill: fg, label),
)

#let panel(title, tag, accent, body) = block(
  width: 100%,
  fill: cardbg,
  stroke: 1.2pt + border,
  radius: 10pt,
  clip: true,
  inset: 0pt,
)[
  #block(
    width: 100%,
    fill: accent.lighten(90%),
    stroke: (bottom: 1.2pt + accent.lighten(55%)),
    inset: (x: 16pt, y: 9.5pt),
  )[
    #grid(
      columns: (1fr, auto),
      align: (left + horizon, right + horizon),
      text(size: 16pt, weight: "bold", fill: navy, title),
      badge(tag, accent, rgb("#ffffff")),
    )
  ]
  #block(width: 100%, inset: (x: 15pt, y: 11pt), body)
]

#let nodebox(w, h, bg, stroke_col, title, sub) = block(
  width: w,
  height: h,
  fill: bg,
  stroke: 1.9pt + stroke_col,
  radius: 7pt,
  inset: (x: 6pt, y: 4pt),
)[
  #align(center + horizon)[
    #text(size: 14pt, weight: "bold", fill: navy, title)
    #v(2pt)
    #text(size: 10.5pt, fill: slate, sub)
  ]
]

// Geometry-only SVG (no <text> elements, so usvg needs no font fallback)
#let svg_hasse_arrows = ```svg
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 220" width="100%" height="100%" preserveAspectRatio="none">
  <defs>
    <marker id="ab" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6" markerHeight="6" orient="auto">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#1d4ed8"/>
    </marker>
    <marker id="ag" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6" markerHeight="6" orient="auto">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#047857"/>
    </marker>
    <marker id="ar" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6" markerHeight="6" orient="auto">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#be123c"/>
    </marker>
  </defs>
  <!-- Background zones -->
  <rect x="4" y="6" width="648" height="208" rx="10" fill="#f1f5f9" stroke="#cbd5e1" stroke-width="1.3" stroke-dasharray="5,4"/>
  <rect x="666" y="6" width="330" height="208" rx="10" fill="#fff1f2" stroke="#fecdd3" stroke-width="1.3"/>

  <!-- Spine solid arrows (y = 76 on 0..205 canvas) -->
  <line x1="107" y1="80" x2="147" y2="80" stroke="#1d4ed8" stroke-width="2.4" marker-end="url(#ab)"/>
  <line x1="266" y1="80" x2="311" y2="80" stroke="#047857" stroke-width="2.6" marker-end="url(#ag)"/>
  <line x1="435" y1="80" x2="468" y2="80" stroke="#047857" stroke-width="2.4" marker-end="url(#ag)"/>
  <line x1="553" y1="80" x2="584" y2="80" stroke="#047857" stroke-width="2.6" marker-end="url(#ag)"/>

  <!-- Heavy-tail CL -> EQ_U CL curved green arrow -->
  <path d="M 286 168 Q 356 164 370 110" fill="none" stroke="#047857" stroke-width="2.4" marker-end="url(#ag)"/>

  <!-- Heavy-tail CL -> Oracle Sep 1 clean routed red dashed curve along bottom channel -->
  <path d="M 286 188 C 460 212, 622 210, 658 60 L 675 60" fill="none" stroke="#be123c" stroke-width="2.0" stroke-dasharray="6,4" marker-end="url(#ar)"/>
</svg>
```.text

// ==================== HEADER BANNER ====================
#block(
  width: 100%,
  fill: navy,
  radius: 11pt,
  inset: (x: 24pt, y: 14pt),
)[
  #grid(
    columns: (1fr, auto),
    align: (left + horizon, right + horizon),
    [
      #text(size: 24.5pt, weight: "bold", fill: rgb("#ffffff"))[
        Quantum Catalytic Space, Permuted Forrelation, & 3+1D Physical Complexity
      ]
      #v(3pt)
      #text(size: 13.5pt, fill: rgb("#93c5fd"))[
        Closing Open Problems of Buhrman–Folkertsma–Mertz–Speelman–Strelchuk–Subramanian–Tupker (`arXiv:2506.16324`) & Girish–Servedio (`ITCS 2026`)
      ]
    ],
    align(right)[
      #text(size: 16pt, weight: "bold", fill: rgb("#f8fafc"))[Ember Arlynx]
      #v(3pt)
      #text(size: 11.5pt, fill: rgb("#cbd5e1"))[`emberian/pvp` • Lean 4.36 (`PvPCore` + `PaperLib`) • Rust 2024]
    ],
  )
]

#v(10pt)

// ==================== MAIN 2x2 GRID ====================
#grid(
  columns: (1.30fr, 1fr),
  column-gutter: 12pt,
  row-gutter: 12pt,

  // ==================== PANEL 1 ====================
  panel(
    "1. Quantum vs. Classical Catalytic Space (BFM+25 Open Problems 1, 3, 4)",
    "HeavyTailQCL + AdaptiveBQCL",
    emerald,
  )[
    // Hybrid SVG-arrows + Native Typst Math Nodes Canvas
    #box(width: 100%, height: 205pt)[
      #image(bytes(svg_hasse_arrows), width: 100%, height: 100%)

      // Zone Titles
      #place(top + left, dx: 14pt, dy: 10pt)[
        #text(size: 10.5pt, weight: "bold", fill: slate)[CATALYTIC LOGSPACE & ONE-CLEAN-QUBIT SPINE ($s = O(log n), c = "poly"(n)$)]
      ]
      #place(top + left, dx: 676pt, dy: 10pt)[
        #text(size: 10.5pt, weight: "bold", fill: crimson)[ORACLE SEPARATIONS (NO RELATIVIZING COLLAPSE)]
      ]

      // Spine Nodes (y = 52pt, height = 48pt)
      #place(top + left, dx: 16pt, dy: 52pt)[
        #nodebox(90pt, 48pt, rgb("#ffffff"), muted, $"BQL"$, $c = 0$)
      ]
      #place(top + left, dx: 148pt, dy: 52pt)[
        #nodebox(116pt, 48pt, bluebg, blue, [CLP & RCLP], $"TC"^1 subset.eq "RCLP"$)
      ]
      #place(top + left, dx: 312pt, dy: 52pt)[
        #nodebox(120pt, 48pt, emeraldbg, emerald, $"EQ"_"U""CL" subset.eq "QCL"$, $epsilon = 0 subset.eq "EQP"$)
      ]
      #place(top + left, dx: 468pt, dy: 52pt)[
        #nodebox(82pt, 48pt, emeraldbg, emerald, $"BQCL"_epsilon$, [Meas+Reset])
      ]
      #place(top + left, dx: 584pt, dy: 52pt)[
        #nodebox(56pt, 48pt, amberbg, amber, $"DQC"_1$, [$1$ Clean])
      ]

      // Arrow Labels on Spine
      #place(top + left, dx: 103pt, dy: 34pt)[
        #text(size: 8.8pt, weight: "bold", fill: blue)[P1 Prop 17]
      ]
      #place(top + left, dx: 266pt, dy: 34pt)[
        #text(size: 9.2pt, weight: "bold", fill: emerald)[P2 Thm 2 ($S_x$)]
      ]
      #place(top + left, dx: 547pt, dy: 34pt)[
        #text(size: 9.5pt, weight: "bold", fill: emerald)[P2 Thm 7]
      ]

      // Heavy-Tail CL Node
      #place(top + left, dx: 148pt, dy: 136pt)[
        #nodebox(136pt, 48pt, violetbg, violet, [Heavy-Tail $"CL"$], $EE[T] <= 2^s, max 2^(Omega(c))$)
      ]
      #place(top + left, dx: 378pt, dy: 136pt)[
        #block(fill: rgb("#ffffff"), stroke: 0.8pt + emerald.lighten(45%), radius: 5pt, inset: (x: 7pt, y: 4pt))[
          #text(size: 10.5pt, weight: "bold", fill: emerald)[P2 Thm 2: $"CL" slash "poly" subset.eq "EQ"_"U""CL" slash "poly"$] \
          #text(size: 9.8pt, fill: slate)[$"DSPACE"(n) subset.eq.not "SIZE"(2^(epsilon n)) ==> "CL" subset.eq "EQ"_"U""CL"$]
        ]
      ]

      // Right-hand Oracle Separation Cards
      #place(top + left, dx: 676pt, dy: 34pt)[
        #block(width: 306pt, fill: rgb("#ffffff"), stroke: 1.4pt + crimson, radius: 6pt, inset: (x: 8pt, y: 5pt))[
          #text(size: 11pt, weight: "bold", fill: crimson)[P2 Thm 4: $"CL"^O subset.eq.not "QCL"^O$ & $"EQ"_"U""CL"_(2^(-Omega(n)))^O subset.eq.not "QCL"^O$] \
          #text(size: 9.8pt, fill: slate)[Falling-factorial matching $D(N_0)=0 ==> T >= (2^n+1)/2$]
        ]
      ]
      #place(top + left, dx: 676pt, dy: 93pt)[
        #block(width: 306pt, fill: rgb("#ffffff"), stroke: 1.4pt + crimson, radius: 6pt, inset: (x: 8pt, y: 5pt))[
          #text(size: 11pt, weight: "bold", fill: crimson)[P2 Prop 8: $"QNC"^(0,O) subset.eq.not "BQCL"_epsilon^O union "DQC"_1^O union "BPP"^O$] \
          #text(size: 9.8pt, fill: slate)[Depth-4 Dual-Subspace $(S, S^perp)$ vs. $2^(Omega(n))$ BBBV purity]
        ]
      ]
      #place(top + left, dx: 676pt, dy: 152pt)[
        #block(width: 306pt, fill: rgb("#ffffff"), stroke: 1.4pt + crimson, radius: 6pt, inset: (x: 8pt, y: 5pt))[
          #text(size: 11pt, weight: "bold", fill: crimson)[Paper 1: Two-Rung Uniform `URASC` Refutation] \
          #text(size: 9.8pt, fill: slate)[Exact Dictator ($T >= 2^(m-s)/12$) + Sublinear `2-FORR`]
        ]
      ]
    ]

    #v(6pt)
    // Mechanism strip
    #grid(
      columns: (1.28fr, 1fr),
      column-gutter: 10pt,
      block(fill: bluebg, stroke: 0.9pt + blue.lighten(50%), radius: 7pt, inset: 8.5pt)[
        #text(size: 11.5pt, weight: "bold", fill: blue)[Truncated Bennett Probe $P_x = (I ⊗ U^dagger) dot "CCNOT"_"root,ans->hit" dot (I ⊗ U)$]
        #v(2pt)
        - *Fast ($t(tau) <= T_"cut"$):* Stalls $T_"cut" - t(tau)$ steps; $U^dagger$ uncomputes variable clock.
        - *Slow $2^(Omega(c))$ ($t(tau) > T_"cut"$):* $"root"=0 ==> "CCNOT"=I ==> U^dagger U = I$ (zero EPR error).
        - *$M = n+c+1$ shifts* cover all $(x, tau)$; symmetric $W_"fwd"^dagger "CNOT" W_"fwd"$ uncomputes count.
      ],
      block(fill: emeraldbg, stroke: 0.9pt + emerald.lighten(50%), radius: 7pt, inset: 8.5pt)[
        #text(size: 11.5pt, weight: "bold", fill: emerald)[Quantum Catalytic Ben-Or–Cleve (`P2 Prop 8(3)–(4)`)]
        #v(2pt)
        - *Lie No-Go:* Connected $G subset.eq U(2^c) ==> [A, V B V^dagger] = I_c$ ($det = 1$).
        - *Finite $FF_q$:* $[I ⊗ X_q^a, W_q (I ⊗ X_q^b) W_q^dagger] = X_q^(a b) ⊗ I$ in $q^2 < q^3$ states.
        - *Zero-Clean `NC¹` Phase ($s=0, c=1$):* $[U_"tree"(x), Z] = (-1)^(f(x)) I_2$.
      ],
    )
    #v(6pt)
    #grid(
      columns: (1.08fr, 1fr),
      column-gutter: 10pt,
      block(fill: rgb("#f8fafc"), stroke: 0.8pt + border, radius: 7pt, inset: 8pt)[
        *Resolving `BFM+25` OP4 (`BQCL` $subset.eq$ `DQC₁`, `P2 Thm 7`):* Unreachable resets inflate $kappa(A) = Omega(2^(c/2))$, but CPTP Frobenius $norm(M_cal(F))_F^2 <= 4^(s+c)$ + Binomial Szegedy walk cancels $4^c$:
        $ p_0 = 1/2 + (1 + sqrt(2)) / (2 K dot 2^(s/2)) ((2 p_"acc" - 1) plus.minus epsilon), quad epsilon < 1/12 $
      ],
      block(fill: rgb("#f8fafc"), stroke: 0.8pt + border, radius: 7pt, inset: 8pt)[
        *Clifford No-Go vs. QSVT-RIP (`P2 Thm 5`):* Every $C in "Cl"_c$ admits isotropic stabilizer support $<= 2^(ceil(c/2))$ in *both* bases ($norm(Pi_B C Pi_B)_"op" = 1$), whereas Haar/RIP $V$ + Bennett Chebyshev QSVT yields $"CL" subset.eq "EQ"_"U""CL"_(2^(-Omega(n)))^V$.
      ],
    )
  ],

  // ==================== PANEL 2 ====================
  panel(
    "2. Permuted ROBP 2-Forrelation Phase Diagram & Extremal Breaks",
    "w*_count = 3  <  w*_bent = 4",
    crimson,
  )[
    #grid(
      columns: (1.08fr, 1fr),
      column-gutter: 10pt,
      // Left: Native 4x4 Phase Grid Table
      block(width: 100%)[
        #text(size: 12pt, weight: "bold", fill: navy)[Permuted $S(f, g compose pi)$ Grid (#text(weight: "regular", fill: slate)[Exact / $plus.minus 1/"poly"$])]
        #v(4pt)
        #let cellL = table.cell(fill: emeraldbg)[#align(center)[#text(size: 10.5pt, weight: "bold", fill: emerald)[$"L" slash "L"$]]]
        #let cellL2 = table.cell(fill: rgb("#d1fae5"))[#align(center)[#text(size: 10.5pt, weight: "bold", fill: emerald)[$"L" slash "L"$] \ #text(size: 8.5pt, fill: emerald)[$"CP" <= N+1$]]]
        #let cellU = table.cell(fill: amberbg)[#align(center)[#text(size: 10pt, weight: "bold", fill: amber)[`GapP`-c] \ #text(size: 9pt, weight: "bold", fill: emerald)[approx $in "P"$]]]
        #let cellB = table.cell(fill: crimsonbg)[#align(center)[#text(size: 10pt, weight: "bold", fill: crimson)[`GapP`-c] \ #text(size: 8.8pt, weight: "bold", fill: crimson)[$|Phi|=1$ born]]]
        #table(
          columns: (auto, 1fr, 1fr, 1fr, 1fr),
          inset: (x: 4pt, y: 5.5pt),
          stroke: 0.8pt + border,
          align: center + horizon,
          fill: (x, y) => if x == 0 or y == 0 { rgb("#f1f5f9") } else { none },
          [], [*$w_2=1$*], [*$w_2=2$*], [*$w_2=3$*], [*$w_2=4$*],
          [*$w_1=1$*], cellL, cellL, cellL, cellL,
          [*$w_1=2$*], cellL, cellL2, cellL2, cellL2,
          [*$w_1=3$*], cellL, cellL2, cellU, cellU,
          [*$w_1=4$*], cellL, cellL2, cellU, cellB,
        )
      ],

      // Right: Native Vector Bar Chart of Per-Bit Fourier L1 Base
      block(fill: rgb("#f8fafc"), stroke: 0.9pt + border, radius: 8pt, inset: 9pt, width: 100%)[
        #text(size: 11.8pt, weight: "bold", fill: navy)[Fourier Growth Base $lim norm(hat(F))_1^(1 slash N)$]
        #v(2pt)
        #text(size: 9.8pt, fill: crimson, weight: "bold")[Bent Threshold $= sqrt(2) approx 1.4142$ (Parseval)]
        #v(7pt)
        #let barrow(lbl, pct, col, valtxt) = block(below: 7pt, width: 100%)[
          #grid(
            columns: (56pt, 1fr),
            align: (left + horizon, left + horizon),
            text(size: 10.2pt, weight: "bold", fill: slate, lbl),
            box(width: 100%, height: 20pt, fill: rgb("#e2e8f0"), radius: 4pt)[
              #box(width: pct, height: 20pt, fill: col, radius: 4pt)
              #place(left + horizon, dx: if pct < 25% { 38pt } else { 6pt })[
                #text(size: 9.5pt, weight: "bold", fill: if pct < 25% { emerald } else { rgb("#ffffff") }, valtxt)
              ]
            ],
          )
        ]
        #barrow([Width 2], 10%, emerald, [$1.000$ ($<= N+1$)])
        #barrow([Width 3 $S_3$], 76%, blue, [$(1+sqrt(3))/2 = 1.3660$])
        #barrow([Width 3 All], 89%, amber, [$(11/4)^(1/3) = 1.4010 < sqrt(2)$])
        #barrow([Width 4], 100%, crimson, [$sqrt(2) = 1.4142$ (bent)])
      ],
    )

    #v(6pt)
    #block(fill: amberbg, stroke: 0.9pt + amber.lighten(45%), radius: 6pt, inset: 7.5pt)[
      *Width-3 Counting-vs-Correlation Split (`P2 Thm 9(2)–(3)`):* Fixed $S(f_("OR"_2), g_("EVEN"_3) compose pi_G) = 2^(2V+2) \#"VC"(G) - 2^(3V)$ is `#P`-hard in $pi_G$ alone, *yet* 3-step coupled $L_1$-contraction gives *$11/4 < 2 sqrt(2)$* $==> |Phi(f,g)| <= (36/7)(121/128)^(floor(N/3)/2)$ against *every* $g$ (no bent width-3 ROBP for $N >= 3$). Width 4 hits $|Phi|=1$ & `Scaled-PromiseBQP`-hardness.
    ]

    #v(6pt)
    #table(
      columns: (1.28fr, 0.68fr, 1.42fr),
      inset: (x: 7pt, y: 5pt),
      stroke: 0.7pt + border,
      fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { rgb("#ffffff") },
      [*White-Box Extremal (`|Φ|=1`)*], [*Status*], [*Cryptanalysis (`GS26` / `CCM26`)*],
      [Any poly-width ROBP $C_f$ or $C_g$], [#text(fill: emerald, weight: "bold")[Broken (`P`)]], [$(-1)^sigma = (-1)^(g(0^n)) 2^(-m) sum_x (-1)^(f(x))$ (`1` query)],
      [`GS26` deg-$d$ & `CCM26` Gold $cal(M)^\#$], [#text(fill: emerald, weight: "bold")[Broken $O(n^(d+1))$]], [$V_d -> V_2$ Arf & char-2 $B(r_2)r_2 equiv 0$ corank-2 ($O(n^4)$)],
      [Dillon $cal("PS")_"ap"$ & $k=3$ Kasami ANF], [#text(fill: emerald, weight: "bold")[Broken $O(n^5)$]], [$frak("der")_"ext"$ + $J_2$ `[2]`-Lie $FF_4$-proj ($n=22$, `83 ms`)],
      [Opaque `P/poly` Payne $cal(H)$-hyperoval], [#text(fill: crimson, weight: "bold")[Open Frontier]], [$deg = n slash 2$: $frak("der")_"ext" = chevron.l I chevron.r$, $frak("stab")(cal(Q)_F) = frak("gl")(n)$ on $F_m$],
    )
  ],

  // ==================== PANEL 3 ====================
  panel(
    "3. 3+1D Baryonic, Thermodynamic, & Gauge Taxes on Platonic Circuits",
    "WAY + Koszul + BaryonicBounds",
    blue,
  )[
    // Three-rung gauge rigidity cards
    #grid(
      columns: (1fr, 1.05fr, 1.12fr),
      column-gutter: 9pt,
      block(fill: emeraldbg, stroke: 1.1pt + emerald.lighten(45%), radius: 8pt, inset: 9pt, width: 100%)[
        #text(size: 12pt, weight: "bold", fill: emerald)[Rung 1: Global $ZZ_2$ Parity]
        #v(2pt)
        #text(size: 10.5pt, fill: slate)[$[W, Z_R ⊗ Z_C] = 0$ (Koszul)]
        #v(4pt)
        - *Product catalysis:* $W = X_R ⊗ X_C$ on $I_2 / 2$ flips $chevron.l Z_R chevron.r : +1 -> -1$ ($epsilon = 0$).
        - 1D `fSWAP` = matchgate ($det = -1$); 2D bosonic `SWAP` breaks Pfaffian ($plus.minus 2$).
      ],
      block(fill: amberbg, stroke: 1.1pt + amber.lighten(45%), radius: 8pt, inset: 9pt, width: 100%)[
        #text(size: 12pt, weight: "bold", fill: amber)[Rung 2: Global $U(1)$ (WAY / Åberg)]
        #v(2pt)
        #text(size: 10.5pt, fill: slate)[$[W, Q_R + Q_C] = 0$ (Additive Charge)]
        #v(4pt)
        - *First moment only:* $"Tr"_R(rho') = sigma_C$ locks $chevron.l Q_R chevron.r$, but $chevron.l Q_R^2 chevron.r : 0 -> 1$.
        - Size-$L$ ladder drift $= 1/L$ ($H$), $2/L$ ($X$); 2-qubit dual-rail DFS escapes.
      ],
      block(fill: crimsonbg, stroke: 1.3pt + crimson.lighten(40%), radius: 8pt, inset: 9pt, width: 100%)[
        #text(size: 12pt, weight: "bold", fill: crimson)[Rung 3: Local Gauss Law ($nabla dot E = q$)]
        #v(2pt)
        #text(size: 10.5pt, fill: slate)[$Q_R = Phi_(partial R) in cal(Z)(cal(A)_R) subset.eq cal(A)_(overline(R))$]
        #v(4pt)
        - *All moments locked:* $"TV"(p'(Q_R), p(Q_R)) <= D_"tr"(rho'|_(overline(R)), rho|_(overline(R))) = 0$ excludes marginal embezzlement.
        - *Escape:* $Q_R equiv 0$ dipoles & Wilson loops.
      ],
    )
    #v(7pt)
    #grid(
      columns: (1.06fr, 1fr),
      column-gutter: 10pt,
      block(fill: bluebg, stroke: 0.9pt + blue.lighten(55%), radius: 7pt, inset: 8.5pt)[
        *Local-Depolarizing $D_C$-Cancellation & 2D Area Law (`P3 Thm 1`):*
        Under $cal(E)_eta^(⊗ (s+c))$, Pauli weights $w(P) >= 1$ cancel $D_C = 2^c$ identically:
        $ |Pr["acc"] - 1/2| <= sqrt(2^s - 1) / 2 (1 - eta)^T ==> T <= O((log n) / eta) $
        Open reset rate $r$ caps steady negentropy at $N <= r / (2 eta - eta^2) = O(R^2 / eta) << Theta(R^3)$.
      ],
      block(fill: violetbg, stroke: 0.9pt + violet.lighten(55%), radius: 7pt, inset: 8.5pt)[
        *`(3+1)D` Catalytic Inversion, `BQSkinCL`, & Holographic Closure:*
        - *Poincaré–Peierls ($d in {2,3}$):* 3D Ising $6 m^2$ bulk vs. energy-$2$ Toric strings (`BDL26`: $(lambda^3)^2 > 10^(148) >> S_"dS"$).
        - *Dephasing Liberation:* $"CL"^O, "QCL"^O subset.neq "BQSkinCL"^O$; 4-pass $"IP"_2$: 1-bit `CL` beats $S_q$-qubit `BQCL` ($(1-2 epsilon)^2 2^N <= 2^(6 S_q)+1$).
        - *Weinberg–Witten & Firewall:* $-1 + 1 = 0$ $"AdS"_4$ ($2$ TT gravitons), `SM16` $nu_R$ ($-27+3^3=0$), Tsirelson $2 sqrt(2)$ vs. `PR-box` 1-bit collapse.
      ],
    )
  ],

  // ==================== PANEL 4 ====================
  panel(
    "4. Holographic Streaming Separation, Reflective Loop, & Open Thresholds",
    "BQSkinCL vs. BQCL  •  Open Frontiers",
    violet,
  )[
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 10pt,
      block(fill: violetbg, stroke: 0.9pt + violet.lighten(50%), radius: 7pt, inset: 8.5pt, width: 100%)[
        #text(size: 11.5pt, weight: "bold", fill: violet)[`(3+1)D` `BQSkinCL` Streaming Separation ($4$-Pass $"IP"_2$)]
        #v(2pt)
        - *Passive bulk:* $d = 3$ Ising bulk $tilde(Theta)(R^3)$ plus $1$ clean bit; four passes realize Toffoli cancellation
          $ (((tau_0 xor x) and y) xor (tau_0 and y)) = x and y $
          with exact restoration of $tau_0$.
        - *Coherent `BQCL`:* arbitrary prior EPR, steady quantum memory capped at $S_q <= O(R^2 slash eta)$.
        - *Lower bound:* multi-round Nayak–Salzman / CvDNT and a rank-$(4^(3 S_q) + 1)$ CPTP factorization give
          $ (1 - 2 epsilon)^2 2^N <= 2^(6 S_q) + 1. $
      ],
      block(fill: bluebg, stroke: 0.9pt + blue.lighten(50%), radius: 7pt, inset: 8.5pt, width: 100%)[
        #text(size: 11.5pt, weight: "bold", fill: blue)[$(-1) + (+1) = 0$ Weinberg–Witten Gravitational Loop]
        #v(2pt)
        - *In-bulk annihilator:* conjugation by the $45 degree$ Lorentz rotation $R_45$ gives $cal(L)(M) = -M$ on spin-2, hence $-4(2 + sqrt(2)) M = 0$; on spin-1, $cal(L)^2(M) = -M$ and the amplitude survives.
        - *Reflective loop:* 2D surface cooling ($d -> d - 1$, $"CFT"_3$) followed by radial holographic emergence ($d - 1 -> d$, $"AdS"_4$).
        - *Polarization count:*
          $ dim "TT"(d) = ((d + 1)(d - 2)) / 2 = 2 quad "first at" d = 3, $
          and $r^3 <= C R^2 ==> r < R$ terminates the tower.
      ],
    )
    #v(5pt)
    #set text(size: 11.4pt)
    #table(
      columns: (0.82fr, 1.25fr, 1.25fr),
      inset: (x: 6pt, y: 3.6pt),
      stroke: 0.7pt + border,
      align: left + horizon,
      fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { rgb("#ffffff") },
      [*Problem / Threshold*], [*Established Regime*], [*Open Frontier*],
      [Unrelativized $"CL"$ vs. $"BQ"_"U""CL"$],
      [$"CL" slash "poly" subset.eq "EQ"_"U""CL" slash "poly"$; composite-$c$ Kloosterman scar vs. prime $p=5$ ($155$ 2-planes) + Bennett cascade],
      [Asymptotic prime-$p$ Kloosterman contraction $< 1 - 1 slash "poly"(p)$ on $1 slash "poly"(p)$ arbitrary bad sets],
      [Permuted ROBP $k$-Forrelation],
      [$k in {2, 3}$ & 3-perm $k = 4$: $in "PromiseBPP"$; 4-perm $k = 4$ width $4$: scale-$1$ cubic `IQP` (`#P`-hard)],
      [Derandomizing width-$4$ permuted `2-Forr` from $"PromiseBPP"$ to $"PromiseP"$ (or constant-gap `BQP`-c)],
      [White-Box Extremal ($|Phi| = 1$)],
      [ROBP $in "P"$; `GS26` $O(n^(d+1))$; `CCM26` Gold $O(n^4)$; Dillon $cal("PS")_"ap"$, $k=3$ Kasami ($n=22$), & Niho ANFs],
      [Opaque `P/poly` Boolean circuits for degree-$n slash 2$ Payne $cal(H)$-class hyperoval bent functions],
      [`(3+1)D` `SMG` & Grav QEC],
      [$"Cl"_(8,0)$ `[8,4,4]`/`16`-mode `SMG` ($Delta E = 14$, `0/28` bilinears) + `Spin(10)` `SM16` + $k$-cube multipoles],
      [`(3+1)D` continuum chiral lattice RG ($dim[psi^4] = 6 > 4$) & 3D QEC vs. coherent $N^2$ bremsstrahlung],
    )
  ],
)
