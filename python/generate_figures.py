#!/usr/bin/env python3
"""
Generate publication-grade quantitative vector PDF figures for the paper
directly from the verified circuit files in data/.

Outputs:
  - paper/fig_pareto_frontier.pdf
  - paper/fig_matrix_sparsity.pdf
  - paper/fig_depth_profiles.pdf
"""

import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(ROOT, "data")
PAPER_DIR = os.path.join(ROOT, "paper")

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Computer Modern Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def load_circuit(fname):
    path = os.path.join(DATA_DIR, fname)
    gxor_gates, sxor_gates, rows = [], [], []
    outs, perm = None, None
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            if s.startswith("GATE "):
                p = s.split()
                gxor_gates.append((int(p[1]), int(p[3]), int(p[5])))
            elif s.startswith("OUTS "):
                outs = [int(x) for x in s.split()[1:]]
            elif s.startswith("XOR "):
                p = s.split()
                sxor_gates.append((int(p[1]), int(p[2])))
            elif s.startswith("PERM "):
                perm = [int(x) for x in s.split()[1:]]
            elif s.startswith("ROW "):
                rows.append(int(s.split()[2], 16))
    N = len(rows)
    gate_depths = []
    if sxor_gates:
        dp = [0] * N
        for d, s in sxor_gates:
            nd = max(dp[d], dp[s]) + 1
            dp[d] = nd
            gate_depths.append(nd)
        max_depth = max(dp)
    else:
        dp = [0] * N
        for _, a, b in gxor_gates:
            nd = max(dp[a], dp[b]) + 1
            dp.append(nd)
            gate_depths.append(nd)
        max_depth = max(dp[o] for o in outs)
    mat = np.zeros((N, N), dtype=int)
    for r, val in enumerate(rows):
        for c in range(N):
            mat[r, c] = (val >> c) & 1
    return {
        "N": N,
        "mat": mat,
        "rows": rows,
        "gate_depths": gate_depths,
        "max_depth": max_depth,
        "n_gates": len(gate_depths),
        "is_sxor": bool(sxor_gates),
    }


def make_fig1_pareto():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # --- Panel A: 32x32 Involutory MDS ---
    # Prior literature
    ax1.scatter([3, 4], [88, 78], marker="s", s=58, color="#4C566A", zorder=4,
                label="Li et al. (ToSC 2019)")
    ax1.scatter([3], [86], marker="D", s=54, facecolors="white", edgecolors="#B45309",
                linewidths=1.6, zorder=5, label="Prior heuristic (depth 3: 86)")
    ax1.scatter([7.15], [70], marker="^", s=62, color="#6B7280", zorder=4,
                label="Yang–Zeng–Wang (DCC 2021, unc.)")
    ax1.scatter([7.15], [68], marker="v", s=58, facecolors="white", edgecolors="#4B5563",
                linewidths=1.4, zorder=4, label="Prior unconstrained (68)")

    # Our new Lean 4.37.0 certified frontier
    our_d32 = [3, 4, 5, 6]
    our_x32 = [87, 73, 69, 68]
    ax1.plot(our_d32, our_x32, color="#1D4ED8", linewidth=1.8, linestyle="-", zorder=3)
    ax1.scatter([4, 5], [73, 69], marker="o", s=74, color="#1D4ED8", edgecolors="white",
                linewidths=0.9, zorder=6, label="This work: g-XOR (Lean 4.37.0)")
    ax1.scatter([3], [87], marker="o", s=66, facecolors="#93C5FD", edgecolors="#1D4ED8",
                linewidths=1.3, zorder=6, label="This work: Hadamard d3 (87)")
    ax1.scatter([6], [68], marker="*", s=145, color="#047857", edgecolors="white",
                linewidths=0.6, zorder=7, label="This work: strict s-XOR (0 ancilla)")

    # Annotations (carefully positioned to avoid any overlap)
    ax1.annotate("88 (ToSC '19)", (3, 88), xytext=(3.14, 89.2), fontsize=7.8, color="#374151")
    ax1.annotate("87 (Hadamard)", (3, 87), xytext=(3.18, 86.8), fontsize=7.8, color="#1D4ED8")
    ax1.annotate("86 (prior heur.)", (3, 86), xytext=(3.35, 84.1), fontsize=7.8, color="#92400E",
                 arrowprops=dict(arrowstyle="->", color="#92400E", lw=0.75))
    ax1.annotate("78 (ToSC '19)", (4, 78), xytext=(4.14, 78.6), fontsize=7.8, color="#374151")
    ax1.annotate("73 (−5 XORs)\nWorld Record", (4, 73), xytext=(4.15, 73.1), fontsize=8.0,
                 fontweight="bold", color="#1D4ED8")
    ax1.annotate("69 @ d5\nPareto Record", (5, 69), xytext=(5.08, 70.1), fontsize=7.9,
                 fontweight="bold", color="#1D4ED8")
    ax1.annotate("68 s-XOR @ d6\n(0 ancilla)", (6, 68), xytext=(5.08, 64.4), fontsize=7.9,
                 fontweight="bold", color="#047857",
                 arrowprops=dict(arrowstyle="->", color="#047857", lw=0.8))
    ax1.annotate("70 (DCC '21)", (7.15, 70), xytext=(6.45, 71.3), fontsize=7.6, color="#4B5563")
    ax1.annotate("68 (unc.)", (7.15, 68), xytext=(6.65, 66.2), fontsize=7.6, color="#4B5563")

    # Vertical dashed divider before unconstrained column
    ax1.axvline(6.55, color="#9CA3AF", linestyle=":", linewidth=0.9)
    ax1.set_xticks([3, 4, 5, 6, 7.15])
    ax1.set_xticklabels(["3", "4", "5", "6", "Unc."])
    ax1.set_xlim(2.7, 7.65)
    ax1.set_ylim(63.5, 92.0)
    ax1.set_xlabel("Exact Logic Depth ($D$)")
    ax1.set_ylabel("2-Input XOR Gate Count")
    ax1.set_title("(a) $32\\times 32$ Involutory MDS ($4\\times 4$ bytes)", pad=8)
    ax1.grid(True, linestyle="--", alpha=0.35, linewidth=0.6)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", fontsize=7.1)

    # --- Panel B: 16x16 Involutory MDS ---
    ax2.scatter([4], [40], marker="s", s=58, color="#4C566A", zorder=4, label="Li et al. (ToSC 2019)")
    ax2.scatter([6.15], [35], marker="^", s=62, color="#6B7280", zorder=4,
                label="Yang–Zeng–Wang (DCC 2021, unc.)")
    ax2.plot([4, 5], [38, 37], color="#1D4ED8", linewidth=1.8, linestyle="-", zorder=3)
    ax2.scatter([4, 5], [38, 37], marker="o", s=74, color="#1D4ED8", edgecolors="white",
                linewidths=0.9, zorder=6, label="This work: g-XOR (Lean 4.37.0)")

    ax2.annotate("40 (ToSC '19)", (4, 40), xytext=(4.12, 40.25), fontsize=8.0, color="#374151")
    ax2.annotate("38 (−2 XORs)\nWorld Record", (4, 38), xytext=(4.12, 38.05), fontsize=8.0,
                 fontweight="bold", color="#1D4ED8")
    ax2.annotate("37 @ d5\nPareto Point", (5, 37), xytext=(4.75, 35.65), fontsize=8.0,
                 fontweight="bold", color="#1D4ED8",
                 arrowprops=dict(arrowstyle="->", color="#1D4ED8", lw=0.8))
    ax2.annotate("35 (DCC '21)", (6.15, 35), xytext=(5.58, 34.15), fontsize=7.8, color="#4B5563")

    ax2.axvline(5.55, color="#9CA3AF", linestyle=":", linewidth=0.9)
    ax2.set_xticks([4, 5, 6.15])
    ax2.set_xticklabels(["4", "5", "Unc."])
    ax2.set_xlim(3.65, 6.65)
    ax2.set_ylim(33.5, 41.8)
    ax2.set_xlabel("Exact Logic Depth ($D$)")
    ax2.set_ylabel("2-Input XOR Gate Count")
    ax2.set_title("(b) $16\\times 16$ Involutory MDS ($4\\times 4$ nibbles)", pad=8)
    ax2.grid(True, linestyle="--", alpha=0.35, linewidth=0.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#D1D5DB", fontsize=7.3)

    fig.tight_layout(w_pad=2.0)
    out = os.path.join(PAPER_DIR, "fig_pareto_frontier.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2_sparsity():
    c73 = load_circuit("inv32_gxor_73_depth4.txt")
    c87 = load_circuit("inv32_gxor_87_depth3.txt")

    fig, axes = plt.subplots(2, 2, figsize=(9.6, 6.4),
                             gridspec_kw={"height_ratios": [3.0, 1.25], "hspace": 0.34, "wspace": 0.25})

    configs = [
        (0, c73, "(a) Jordan-Conjugated Trinomial Involution ($73$ g-XOR, $D=4$)", "#1D4ED8"),
        (1, c87, "(b) Hadamard Involution $H(1,x,x^{-1},x^7)$ ($87$ g-XOR, $D=3$)", "#047857"),
    ]

    for col, c, title, accent in configs:
        ax_m = axes[0, col]
        ax_h = axes[1, col]
        mat = c["mat"]
        ones = int(mat.sum())
        row_wts = mat.sum(axis=1)

        # Binary matrix spy plot
        cmap = matplotlib.colors.ListedColormap(["#F9FAFB", accent])
        ax_m.imshow(mat, cmap=cmap, interpolation="nearest", aspect="equal")
        for b in [8, 16, 24]:
            ax_m.axhline(b - 0.5, color="#111827", linewidth=1.0)
            ax_m.axvline(b - 0.5, color="#111827", linewidth=1.0)
        ax_m.set_xticks([3.5, 11.5, 19.5, 27.5])
        ax_m.set_xticklabels(["Byte 0", "Byte 1", "Byte 2", "Byte 3"])
        ax_m.set_yticks([3.5, 11.5, 19.5, 27.5])
        ax_m.set_yticklabels(["Byte 0", "Byte 1", "Byte 2", "Byte 3"])
        ax_m.set_title(f"{title}\n({ones} nonzeros / 1024 = {100.0*ones/1024:.1f}%, max row wt = {int(row_wts.max())})",
                       fontsize=9.2, pad=6)

        # Row-weight histogram
        vals, cnts = np.unique(row_wts, return_counts=True)
        bars = ax_h.bar(vals, cnts, width=0.62, color=accent, edgecolor="#111827", linewidth=0.6, alpha=0.88)
        for v, cnt in zip(vals, cnts):
            ax_h.text(v, cnt + 0.8, str(cnt), ha="center", va="bottom", fontsize=8.0, fontweight="bold")
        ax_h.set_xlim(3.2, 13.8)
        ax_h.set_ylim(0, max(cnts) + 6)
        ax_h.xaxis.set_major_locator(mticker.MultipleLocator(1))
        ax_h.set_xlabel("Row Hamming Weight (ones per row)")
        ax_h.set_ylabel("Row Count")
        ax_h.grid(True, axis="y", linestyle="--", alpha=0.35, linewidth=0.6)
        ax_h.axvline(8.5, color="#B91C1C", linestyle="--", linewidth=0.9, alpha=0.7)
        ax_h.text(8.65, max(cnts) + 1.5, "$>2^3$ bound", fontsize=7.3, color="#B91C1C")

    out = os.path.join(PAPER_DIR, "fig_matrix_sparsity.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3_depth_profiles():
    specs = [
        ("inv32_gxor_73_depth4.txt", "$32\\times 32$, 73 g-XOR ($D=4$)", "#1D4ED8"),
        ("inv32_gxor_69_depth5.txt", "$32\\times 32$, 69 g-XOR ($D=5$)", "#2563EB"),
        ("inv32_sxor_68_depth6.txt", "$32\\times 32$, 68 s-XOR ($D=6$)", "#047857"),
        ("inv32_gxor_87_depth3.txt", "$32\\times 32$, 87 g-XOR ($D=3$)", "#0F766E"),
        ("inv16_gxor_38_depth4.txt", "$16\\times 16$, 38 g-XOR ($D=4$)", "#7C3AED"),
        ("inv16_gxor_37_depth5.txt", "$16\\times 16$, 37 g-XOR ($D=5$)", "#9333EA"),
    ]

    fig, axes = plt.subplots(2, 3, figsize=(10.2, 5.2), sharey=False)
    for ax, (fname, title, color) in zip(axes.flat, specs):
        c = load_circuit(fname)
        D = c["max_depth"]
        layers = list(range(1, D + 1))
        counts = [sum(1 for d in c["gate_depths"] if d == lv) for lv in layers]
        ax.bar(layers, counts, width=0.58, color=color, edgecolor="#111827", linewidth=0.6, alpha=0.88)
        for lv, cnt in zip(layers, counts):
            ax.text(lv, cnt + max(counts) * 0.03, str(cnt), ha="center", va="bottom",
                    fontsize=8.2, fontweight="bold")
        ax.set_xticks(layers)
        ax.set_xlim(0.4, D + 0.6)
        ax.set_ylim(0, max(counts) * 1.24)
        ax.set_title(title, fontsize=9.3, pad=5)
        ax.set_xlabel("Gate Logic Depth Level ($d$)", fontsize=8.5)
        ax.set_ylabel("XOR Gates", fontsize=8.5)
        ax.grid(True, axis="y", linestyle="--", alpha=0.35, linewidth=0.6)

    fig.tight_layout(h_pad=1.5, w_pad=1.4)
    out = os.path.join(PAPER_DIR, "fig_depth_profiles.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1_pareto()
    make_fig2_sparsity()
    make_fig3_depth_profiles()
