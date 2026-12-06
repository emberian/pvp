"""Reproducible empirical benchmark suite for Blueprint 1:
TL_n(phi) / JW_4 = 0 MPO Compression & Symbolic Rewriting vs.
the Three-Class SU(2)_3 Fibonacci Braid Gauntlet (n = 5..10).

Run:
    PYTHONPATH=src python3 experiments/tl_jw4_probe.py
"""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path

import numpy as np

from pvp_core.tl_fib import FibonacciRep, TemperleyLiebFib, Zeta10
from pvp_core.tl_probe import (
    PHI,
    FibonacciMPO,
    build_fib3_approx_inverse_bank,
    dehornoy_reduce,
    exact_max_mpo_bond_dim,
    make_family_b_unknot,
    make_family_c1_exact_kernel,
    make_family_c2_commutator_braid,
    make_family_c2_disguised_echo,
    make_family_c2_two_stage_echo,
    mpo_forward_trace,
    mpo_midpoint_trace,
    random_braid_word,
    solovay_kitaev_commutator_near_id,
    symbolic_tl_reduce,
    verify_burau_delta3_separation,
)


CHIS = (4, 8, 16, 32)
NS = (5, 6, 7, 8, 9, 10)


def run_exact_algebra_checks() -> dict[str, object]:
    print("=" * 78)
    print("SECTION 0: EXACT ALGEBRAIC KERNEL HIERARCHY (Z[zeta_10] & Fib)")
    print("=" * 78)

    tl4 = TemperleyLiebFib(4)
    s0 = tl4.braid_gen_vec(0)
    cur = tl4.identity_vec()
    s0_order = None
    for p in range(1, 15):
        cur = tl4.mul_vecs(s0, cur)
        if cur == tl4.identity_vec():
            s0_order = p
            break

    # (Delta_3^2)^5 in TL_4(phi)
    g3 = tl4.identity_vec()
    for x in [1, 2] * 3:
        g3 = tl4.mul_vecs(tl4.braid_gen_vec(x - 1), g3)
    v3 = tl4.identity_vec()
    for _ in range(5):
        v3 = tl4.mul_vecs(g3, v3)
    d3_5_in_tl4 = v3 == tl4.identity_vec()

    burau = verify_burau_delta3_separation()

    # (Delta_5^2)^5 in TL_5(phi) vs Fib(5): exact Jordan block N != 0, N^2 == 0!
    tl5 = TemperleyLiebFib(5)
    fib5 = FibonacciRep(5)
    w_d5 = [1, 2, 3, 4] * 25
    d5_in_fib5 = bool(np.allclose(fib5.eval_braid(w_d5), np.eye(fib5.dim), atol=1e-11))
    g5 = tl5.identity_vec()
    for x in [1, 2, 3, 4] * 5:
        g5 = tl5.mul_vecs(tl5.braid_gen_vec(x - 1), g5)
    v5 = tl5.identity_vec()
    for _ in range(5):
        v5 = tl5.mul_vecs(g5, v5)
    id5 = tl5.identity_vec()
    N = [a - b for a, b in zip(v5, id5)]
    N_nonzero = any(c != Zeta10.zero() for c in N)
    N2_zero = all(c == Zeta10.zero() for c in tl5.mul_vecs(N, N))
    v5_sq = tl5.mul_vecs(v5, v5)
    infinite_order_check = v5_sq == [id5[i] + 2 * N[i] for i in range(tl5.dim)]
    in_markov_rad = True
    for idx in range(tl5.dim):
        e = [Zeta10.zero()] * tl5.dim
        e[idx] = Zeta10.one()
        if tl5.markov_trace(tl5.mul_vecs(N, e)) != Zeta10.zero():
            in_markov_rad = False
            break

    # SK commutator witness
    fib3 = FibonacciRep(3)
    c_sk = solovay_kitaev_commutator_near_id()
    U_sk = fib3.eval_braid(c_sk)
    sk_op_err = float(np.linalg.norm(U_sk - np.eye(3), 2))
    sk_tr = float(fib3.normalized_markov_trace(U_sk).real)
    dw_sk, _, _ = dehornoy_reduce(c_sk)

    print(f"  sigma_0 order in TL_4(phi):                   {s0_order}")
    print(f"  (Delta_3^2)^5 == 1 in TL_4(phi):              {d3_5_in_tl4}")
    print(f"  Burau(t=e^{{i*pi/5}}): s_i^10=I, (D3^2)^5=-I:  {burau}")
    print(f"  (Delta_5^2)^5 == I in Fib(5):                 {d5_in_fib5}")
    print(f"  (Delta_5^2)^5 == 1+N in TL_5: N!=0={N_nonzero}, N^2=0={N2_zero}, rad={in_markov_rad}, v^2=1+2N={infinite_order_check}")
    print(f"  SK commutator [w1, s1 w1 s1^-1]: len={len(c_sk)}, Dehornoy={len(dw_sk)}, op_err={sk_op_err:.6f}, tr={sk_tr:.6f}")

    return {
        "s0_order": s0_order,
        "d3_5_in_tl4": d3_5_in_tl4,
        "burau": burau,
        "d5_in_fib5": d5_in_fib5,
        "tl5_jordan": {
            "N_nonzero": N_nonzero,
            "N2_zero": N2_zero,
            "in_markov_rad": in_markov_rad,
            "v_sq_eq_1_plus_2N": infinite_order_check,
        },
        "sk_commutator": {
            "len": len(c_sk),
            "dehornoy_len": len(dw_sk),
            "op_err": sk_op_err,
            "trace": sk_tr,
        },
    }


def run_entanglement_scaling(rng: random.Random) -> list[dict[str, object]]:
    print("\n" + "=" * 78)
    print("SECTION 1: EXACT OPERATOR SCHMIDT SPECTRUM & VOLUME-LAW BARRIER (n = 5..10)")
    print("=" * 78)
    rows: list[dict[str, object]] = []
    for n in NS:
        fib = FibonacciRep(n)
        chi_max = exact_max_mpo_bond_dim(n)
        # Scramble with a deep random braid word of length 30*n
        w = random_braid_word(n, 30 * n, rng)
        mpo = FibonacciMPO(n, chi=None)
        mpo.apply_word(w)
        # Find the widest bond (center cut)
        bdims = [t.shape[3] for t in mpo.tensors[:-1]]
        peak_cut = int(np.argmax(bdims))
        mpo._move_center(peak_cut)
        A = mpo.tensors[peak_cut]
        S = np.linalg.svd(A.reshape(-1, A.shape[3]), compute_uv=False)
        S2 = (S**2) / np.sum(S**2)
        rank = int(np.sum(S > 1e-10))
        eff_rank = float(1.0 / np.sum(S2**2))
        s_ent = float(-np.sum(S2[S2 > 1e-15] * np.log(S2[S2 > 1e-15])))
        retained = {chi: float(np.sum(S2[:chi])) for chi in CHIS}
        row = {
            "n": n,
            "fib_dim": fib.dim,
            "phi_n": float(PHI**n),
            "chi_max": chi_max,
            "observed_rank": rank,
            "eff_rank": eff_rank,
            "S_op_nats": s_ent,
            "retained_weight": retained,
        }
        rows.append(row)
        print(
            f"  n={n:2d} D={fib.dim:3d} chi_max={chi_max:2d} rank={rank:2d} "
            f"R_eff={eff_rank:5.1f} S_op={s_ent:.3f} | "
            f"wt(chi=4,8,16,32)=({retained[4]:.3f}, {retained[8]:.3f}, {retained[16]:.3f}, {retained[32]:.3f})"
        )
    return rows


def run_family_a(rng: random.Random) -> list[dict[str, object]]:
    print("\n" + "=" * 78)
    print("SECTION 2: FAMILY A — CHAOTIC RANDOM BRAIDS (t = 40, 80, 160)")
    print("=" * 78)
    rows: list[dict[str, object]] = []
    for n in NS:
        fib = FibonacciRep(n)
        haar_pred = math.sqrt(1.0 + PHI**2) / (PHI**n)
        t_stats = {}
        for t in (40, 80, 160):
            abs_trs = []
            for _ in range(12):
                w = random_braid_word(n, t, rng)
                tr = fib.normalized_markov_trace(fib.eval_braid(w))
                abs_trs.append(abs(tr))
            rms = float(math.sqrt(np.mean(np.array(abs_trs) ** 2)))
            t_stats[t] = {"mean": float(np.mean(abs_trs)), "rms": rms, "max": float(np.max(abs_trs))}

        # Measure MPO error vs chi on 3 trials of t=120
        mpo_errs = {chi: [] for chi in CHIS}
        mpo_norms = {chi: [] for chi in CHIS}
        zero_errs = []
        for _ in range(3):
            w = random_braid_word(n, 120, rng)
            tr_ex = fib.normalized_markov_trace(fib.eval_braid(w))
            zero_errs.append(abs(tr_ex))
            for chi in CHIS:
                res = mpo_forward_trace(n, w, chi=chi)
                mpo_errs[chi].append(abs(res.trace - tr_ex))
                mpo_norms[chi].append(res.retained_norm)

        row = {
            "n": n,
            "haar_rms_theory": haar_pred,
            "t_stats": t_stats,
            "t120_zero_err": float(np.mean(zero_errs)),
            "t120_mpo_err": {chi: float(np.mean(mpo_errs[chi])) for chi in CHIS},
            "t120_mpo_norm": {chi: float(np.mean(mpo_norms[chi])) for chi in CHIS},
        }
        rows.append(row)
        print(
            f"  n={n:2d} Haar={haar_pred:.4f} | RMS(t=40,80,160)=({t_stats[40]['rms']:.4f}, "
            f"{t_stats[80]['rms']:.4f}, {t_stats[160]['rms']:.4f}) | "
            f"t=120 zero_err={row['t120_zero_err']:.4f}, "
            f"MPO_err(4,8,16,32)=({row['t120_mpo_err'][4]:.4f}, {row['t120_mpo_err'][8]:.4f}, "
            f"{row['t120_mpo_err'][16]:.4f}, {row['t120_mpo_err'][32]:.4f}) "
            f"norm(8)={row['t120_mpo_norm'][8]:.3f}"
        )
    return rows


def run_family_b(rng: random.Random) -> list[dict[str, object]]:
    print("\n" + "=" * 78)
    print("SECTION 3: FAMILY B — ARTIN-SCRAMBLED BRAID UNKNOTS (b == 1 in B_n, tr == 1.0)")
    print("=" * 78)
    rows: list[dict[str, object]] = []
    for n in NS:
        fib = FibonacciRep(n)
        half_len = max(55, 14 * n)
        lens = []
        deh_lens = []
        deh_ms = []
        fwd_errs = {chi: [] for chi in CHIS}
        fwd_norms = {chi: [] for chi in CHIS}
        mid_raw_errs = {chi: [] for chi in CHIS}
        mid_cos_errs = {chi: [] for chi in CHIS}

        for _ in range(3):
            w = make_family_b_unknot(n, half_len=half_len, rng=rng, scramble_steps=320)
            tr_ex = fib.normalized_markov_trace(fib.eval_braid(w))
            assert abs(tr_ex - 1.0) < 1e-10, f"Unknot trace drift: {tr_ex}"
            lens.append(len(w))

            t0 = time.perf_counter()
            dw, _, conv = dehornoy_reduce(w)
            deh_ms.append((time.perf_counter() - t0) * 1000.0)
            assert conv and len(dw) == 0, f"Dehornoy failed on unknot: len={len(dw)}, conv={conv}"
            deh_lens.append(len(dw))

            for chi in CHIS:
                res = mpo_forward_trace(n, w, chi=chi)
                fwd_errs[chi].append(abs(res.trace - tr_ex))
                fwd_norms[chi].append(res.retained_norm)
                raw_m, cos_m, _, _ = mpo_midpoint_trace(n, w, chi=chi)
                mid_raw_errs[chi].append(abs(raw_m - tr_ex))
                mid_cos_errs[chi].append(abs(cos_m - tr_ex))

        row = {
            "n": n,
            "mean_len": float(np.mean(lens)),
            "dehornoy_collapsed": all(x == 0 for x in deh_lens),
            "dehornoy_ms": float(np.mean(deh_ms)),
            "fwd_err": {chi: float(np.mean(fwd_errs[chi])) for chi in CHIS},
            "fwd_norm": {chi: float(np.mean(fwd_norms[chi])) for chi in CHIS},
            "mid_raw_err": {chi: float(np.mean(mid_raw_errs[chi])) for chi in CHIS},
            "mid_cos_err": {chi: float(np.mean(mid_cos_errs[chi])) for chi in CHIS},
        }
        rows.append(row)
        print(
            f"  n={n:2d} len={row['mean_len']:5.1f} | Dehornoy=0 ({row['dehornoy_ms']:4.1f}ms) | "
            f"Fwd err(4,8,16,32)=({row['fwd_err'][4]:.3f}, {row['fwd_err'][8]:.3f}, "
            f"{row['fwd_err'][16]:.3f}, {row['fwd_err'][32]:.3f}) | "
            f"MidRaw err(8,16)=({row['mid_raw_err'][8]:.3f}, {row['mid_raw_err'][16]:.3f})"
        )
    return rows


def run_family_c1(rng: random.Random) -> list[dict[str, object]]:
    print("\n" + "=" * 78)
    print("SECTION 4: FAMILY C1 — EXACT KERNEL OF B_n -> TL_n(phi)/<JW_4> (b != 1 in B_n)")
    print("=" * 78)
    rows: list[dict[str, object]] = []
    configs = [
        ("C1a-s10-1c", "sigma10", 1),
        ("C1a-s10-2c", "sigma10", 2),
        ("C1a-s10-3c", "sigma10", 3),
        ("C1b-D3^10", "delta3", 1),
        ("C1c-D5^10", "delta5", 1),
    ]
    for n in NS:
        fib = FibonacciRep(n)
        for label, kind, n_conj in configs:
            half_len = max(36, 8 * n) if kind != "delta5" else max(28, 6 * n)
            w = make_family_c1_exact_kernel(n, half_len=half_len, rng=rng, num_conjugates=n_conj, kernel_kind=kind)
            tr_ex = fib.normalized_markov_trace(fib.eval_braid(w))
            assert abs(tr_ex - 1.0) < 1e-10, f"Exact kernel trace drift on {label}: {tr_ex}"
            dw, _, _ = dehornoy_reduce(w)
            sym = symbolic_tl_reduce(w, allow_cyclic=True)

            # Evaluate Forward MPO on representative chi
            fwd_errs = {}
            for chi in CHIS:
                res = mpo_forward_trace(n, w, chi=chi)
                fwd_errs[chi] = float(abs(res.trace - tr_ex))

            row = {
                "n": n,
                "subtype": label,
                "len": len(w),
                "dehornoy_len": len(dw),
                "sym_tl_len": sym.final_len,
                "sym_tl_collapsed": sym.collapsed,
                "fwd_err": fwd_errs,
            }
            rows.append(row)
            if n in (5, 7, 9, 10) or label in ("C1a-s10-2c", "C1c-D5^10"):
                print(
                    f"  n={n:2d} {label:10s} len={len(w):3d} | Dehornoy={len(dw):3d} | "
                    f"SymTL={sym.final_len:3d} ({'OK' if sym.collapsed else 'FAIL'}) | "
                    f"Fwd err(4,8,16,32)=({fwd_errs[4]:.3f}, {fwd_errs[8]:.3f}, {fwd_errs[16]:.3f}, {fwd_errs[32]:.3f})"
                )
    return rows


def run_family_c2(rng: random.Random) -> dict[str, list[dict[str, object]]]:
    print("\n" + "=" * 78)
    print("SECTION 5: FAMILY C2 — SOLOVAY-KITAEV NEAR-KERNEL & DISGUISED FIBONACCI ECHOES")
    print("=" * 78)
    bank = build_fib3_approx_inverse_bank()
    print(f"  Loaded SK Fib(3) bank: {len(bank)} pairs, op_err={bank[0].op_err:.6f}")

    # 5A: Pure Non-Algebraic Disguised Brick-Wall Echoes (0% exact inverses!)
    print("\n  --- C2a: Pure Non-Algebraic Brick-Wall Disguised Echoes (YES vs NO) ---")
    c2a_rows: list[dict[str, object]] = []
    layers_by_n = {5: 6, 6: 6, 7: 8, 8: 8, 9: 10, 10: 10}
    for n in NS:
        fib = FibonacciRep(n)
        layers = layers_by_n[n]
        yes_w, no_w = make_family_c2_disguised_echo(n, layers=layers, rng=rng, shifted=False, pair_bank=bank)
        tr_y = fib.normalized_markov_trace(fib.eval_braid(yes_w))
        tr_n = fib.normalized_markov_trace(fib.eval_braid(no_w))
        dw_y, _, _ = dehornoy_reduce(yes_w)
        sym_y = symbolic_tl_reduce(yes_w, allow_cyclic=True)

        fwd_y, fwd_y_err, fwd_n = {}, {}, {}
        mid_raw_y, mid_raw_err, mid_cos_y, mid_cos_n = {}, {}, {}, {}
        for chi in CHIS:
            ry = mpo_forward_trace(n, yes_w, chi=chi)
            rn = mpo_forward_trace(n, no_w, chi=chi)
            fwd_y[chi] = float(abs(ry.trace))
            fwd_y_err[chi] = float(abs(ry.trace - tr_y))
            fwd_n[chi] = float(abs(rn.trace))

            my_r, my_c, _, _ = mpo_midpoint_trace(n, yes_w, chi=chi)
            mn_r, mn_c, _, _ = mpo_midpoint_trace(n, no_w, chi=chi)
            mid_raw_y[chi] = float(abs(my_r))
            mid_raw_err[chi] = float(abs(my_r - tr_y))
            mid_cos_y[chi] = float(abs(my_c))
            mid_cos_n[chi] = float(abs(mn_c))

        row = {
            "n": n,
            "layers": layers,
            "len_yes": len(yes_w),
            "len_no": len(no_w),
            "exact_yes_abs": float(abs(tr_y)),
            "exact_yes_real": float(tr_y.real),
            "exact_no_abs": float(abs(tr_n)),
            "dehornoy_len": len(dw_y),
            "sym_tl_len": sym_y.final_len,
            "fwd_yes": fwd_y,
            "fwd_yes_err": fwd_y_err,
            "fwd_no": fwd_n,
            "mid_raw_yes": mid_raw_y,
            "mid_raw_err": mid_raw_err,
            "mid_cos_yes": mid_cos_y,
            "mid_cos_no": mid_cos_n,
        }
        c2a_rows.append(row)
        print(
            f"  n={n:2d} (L={layers:2d}, len={len(yes_w):3d}): exact Y={abs(tr_y):.4f}, N={abs(tr_n):.4f} | "
            f"Deh={len(dw_y):3d}, SymTL={sym_y.final_len:3d}\n"
            f"       Fwd err(4,8,16,32)=({fwd_y_err[4]:.3f}, {fwd_y_err[8]:.3f}, {fwd_y_err[16]:.3f}, {fwd_y_err[32]:.3f}) | "
            f"Fwd |Y|=( {fwd_y[4]:.3f}, {fwd_y[8]:.3f}, {fwd_y[16]:.3f}, {fwd_y[32]:.3f} )\n"
            f"       MidRaw err(4,8,16,32)=({mid_raw_err[4]:.3f}, {mid_raw_err[8]:.3f}, {mid_raw_err[16]:.3f}, {mid_raw_err[32]:.3f}) | "
            f"MidCos |Y|=({mid_cos_y[4]:.3f}, {mid_cos_y[8]:.3f}, {mid_cos_y[16]:.3f}, {mid_cos_y[32]:.3f})"
        )

    # 5B: Conjugated Solovay-Kitaev Iterated Commutators locked by SK outer wall
    print("\n  --- C2b: Conjugated Solovay-Kitaev Iterated Commutator Braids ---")
    c2b_rows: list[dict[str, object]] = []
    for n in NS:
        fib = FibonacciRep(n)
        conj_len = max(60, 16 * n)
        yes_w, no_w = make_family_c2_commutator_braid(n, rng=rng, conjugator_len=conj_len, pair_bank=bank)
        tr_y = fib.normalized_markov_trace(fib.eval_braid(yes_w))
        tr_n = fib.normalized_markov_trace(fib.eval_braid(no_w))
        dw_y, _, _ = dehornoy_reduce(yes_w)
        sym_y = symbolic_tl_reduce(yes_w, allow_cyclic=True)

        fwd_y_err, mid_raw_err, mid_cos_y = {}, {}, {}
        for chi in CHIS:
            ry = mpo_forward_trace(n, yes_w, chi=chi)
            fwd_y_err[chi] = float(abs(ry.trace - tr_y))
            my_r, my_c, _, _ = mpo_midpoint_trace(n, yes_w, chi=chi)
            mid_raw_err[chi] = float(abs(my_r - tr_y))
            mid_cos_y[chi] = float(abs(my_c))

        row = {
            "n": n,
            "conj_len": conj_len,
            "len_yes": len(yes_w),
            "exact_yes_abs": float(abs(tr_y)),
            "exact_no_abs": float(abs(tr_n)),
            "dehornoy_len": len(dw_y),
            "sym_tl_len": sym_y.final_len,
            "fwd_yes_err": fwd_y_err,
            "mid_raw_err": mid_raw_err,
            "mid_cos_yes": mid_cos_y,
        }
        c2b_rows.append(row)
        print(
            f"  n={n:2d} (len={len(yes_w):3d}): exact Y={abs(tr_y):.4f}, N={abs(tr_n):.4f} | "
            f"Deh={len(dw_y):3d}, SymTL={sym_y.final_len:3d} | "
            f"Fwd err(4,8,16,32)=({fwd_y_err[4]:.3f}, {fwd_y_err[8]:.3f}, {fwd_y_err[16]:.3f}, {fwd_y_err[32]:.3f}) | "
            f"MidCos |Y|(4,8,16)=({mid_cos_y[4]:.3f}, {mid_cos_y[8]:.3f}, {mid_cos_y[16]:.3f})"
        )

    # 5C: Two-Stage Disguised Echoes E_1 * E_2 (defeats EVEN cosine-normalized Midpoint MPO!)
    print("\n  --- C2c: Two-Stage Disguised Echoes E_1 * E_2 (Midpoint Cosine Killer) ---")
    c2c_rows: list[dict[str, object]] = []
    for n in (7, 8, 9, 10):
        fib = FibonacciRep(n)
        lps = 7 if n >= 9 else 6
        yes_w, no_w = make_family_c2_two_stage_echo(n, layers_per_stage=lps, rng=rng, pair_bank=bank)
        tr_y = fib.normalized_markov_trace(fib.eval_braid(yes_w))
        tr_n = fib.normalized_markov_trace(fib.eval_braid(no_w))
        dw_y, _, _ = dehornoy_reduce(yes_w)
        sym_y = symbolic_tl_reduce(yes_w, allow_cyclic=True)

        fwd_err, mid_raw_err, mid_cos_y, mid_cos_n = {}, {}, {}, {}
        for chi in CHIS:
            ry = mpo_forward_trace(n, yes_w, chi=chi)
            fwd_err[chi] = float(abs(ry.trace - tr_y))
            my_r, my_c, _, _ = mpo_midpoint_trace(n, yes_w, chi=chi)
            mn_r, mn_c, _, _ = mpo_midpoint_trace(n, no_w, chi=chi)
            mid_raw_err[chi] = float(abs(my_r - tr_y))
            mid_cos_y[chi] = float(abs(my_c))
            mid_cos_n[chi] = float(abs(mn_c))

        row = {
            "n": n,
            "layers_per_stage": lps,
            "len_yes": len(yes_w),
            "exact_yes_abs": float(abs(tr_y)),
            "exact_no_abs": float(abs(tr_n)),
            "dehornoy_len": len(dw_y),
            "sym_tl_len": sym_y.final_len,
            "fwd_yes_err": fwd_err,
            "mid_raw_err": mid_raw_err,
            "mid_cos_yes": mid_cos_y,
            "mid_cos_no": mid_cos_n,
        }
        c2c_rows.append(row)
        print(
            f"  n={n:2d} (len={len(yes_w):4d}): exact Y={abs(tr_y):.4f}, N={abs(tr_n):.4f} | "
            f"Deh={len(dw_y):4d}, SymTL={sym_y.final_len:4d}\n"
            f"       Fwd err(4,8,16,32)=({fwd_err[4]:.3f}, {fwd_err[8]:.3f}, {fwd_err[16]:.3f}, {fwd_err[32]:.3f}) | "
            f"MidRaw err=({mid_raw_err[4]:.3f}, {mid_raw_err[8]:.3f}, {mid_raw_err[16]:.3f}, {mid_raw_err[32]:.3f})\n"
            f"       MidCos |Y|=({mid_cos_y[4]:.3f}, {mid_cos_y[8]:.3f}, {mid_cos_y[16]:.3f}, {mid_cos_y[32]:.3f}) vs "
            f"|N|=({mid_cos_n[4]:.3f}, {mid_cos_n[8]:.3f}, {mid_cos_n[16]:.3f}, {mid_cos_n[32]:.3f})"
        )

    return {"c2a": c2a_rows, "c2b": c2b_rows, "c2c": c2c_rows}


def main() -> None:
    t_start = time.perf_counter()
    rng = random.Random(20261205)

    results = {
        "exact_algebra": run_exact_algebra_checks(),
        "entanglement_scaling": run_entanglement_scaling(rng),
        "family_a": run_family_a(rng),
        "family_b": run_family_b(rng),
        "family_c1": run_family_c1(rng),
        "family_c2": run_family_c2(rng),
    }
    elapsed = time.perf_counter() - t_start
    print(f"\nALL BENCHMARKS COMPLETE in {elapsed:.1f}s!")

    out_path = Path("notes/tl_jw4_results.json")
    out_path.write_text(json.dumps(results, indent=2))
    print(f"Saved raw results JSON to {out_path}")


if __name__ == "__main__":
    main()
