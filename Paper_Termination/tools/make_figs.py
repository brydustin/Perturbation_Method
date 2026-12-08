"""Figures for the paper: array layouts, one run of the changed method, corrections versus focus, and
the schematic of the grid-cell argument.  Simulations are floating point (numpy), with the rules of
the changed method (G_Method.thy) and the first-index tie rule.
usage: make_figs.py [1|2|3|4 ...]   (default: all four)"""
import os, sys
for _v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"): os.environ[_v] = "1"
import numpy as np
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TC = os.path.join(os.path.dirname(HERE), "Termination_Counterexample")
sys.path.insert(0, TC)
from pm_core import steer, PHI, K0, M
matplotlib.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans", "font.size": 8,
                            "mathtext.fontset": "dejavusans", "axes.linewidth": 0.6})
INK, INK2, GRIDC, SHADE = "#0b0b0b", "#52514e", "#e6e5e1", "#f0efec"
AXC, DGC = "#2a78d6", "#eb6834"          # validated pair (dataviz validate_palette.js, light mode)
FIG = os.path.join(HERE, "figs")
N = 9
ARRAYS = {"double cross": ("double_cross.txt", 23 / 1024, 26, AXC),
          "octagon": ("octagon_d4.txt", 9 / 512, 14, DGC)}

def pos(name):
    return np.loadtxt(os.path.join(TC, "checker", name)) * 1000.0      # mm

def tidy(ax):
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    ax.tick_params(colors=INK2, labelsize=7, length=2)
    ax.grid(color=GRIDC, lw=0.5); ax.set_axisbelow(True)

def fpeaks(P):
    pr, nx = np.roll(P, 1), np.roll(P, -1)
    return np.flatnonzero((P >= pr) & (P >= nx) & ((P > pr) | (P > nx)))

def grun(x, y, t, dl, maxit=200):
    """Run of the changed method: returns final weights, the corrected indices, the main peak, stopped?"""
    K = steer(x, y, PHI)
    A = np.conj(steer(x, y, t)[:, 0])
    seq = []
    while True:
        P = np.abs(A @ K) ** 2
        pk = fpeaks(P)
        m0 = int(pk[np.argmin(np.abs(np.angle(np.exp(1j * (PHI[pk] - t)))))])
        thr = P.max() / 100 - dl
        E = [int(m) for m in pk if m not in (m0, (m0 - 1) % M, (m0 + 1) % M) and P[m] > thr]
        if not E or len(seq) >= maxit:
            return A, seq, m0, bool(not E)
        s = max(E, key=lambda m: (P[m], -m))
        v = np.exp(1j * K0 * (x * np.cos(PHI[s]) + y * np.sin(PHI[s])))
        A = A - (A @ v) / N * np.conj(v)
        seq.append(s)

def fig1():  # layouts of the two arrays
    fig, axs = plt.subplots(1, 2, figsize=(5.2, 2.75))
    for ax, (fname, title) in zip(axs, [("double_cross.txt", "double cross"), ("octagon_d4.txt", "octagon")]):
        xy = pos(fname); r = np.hypot(xy[:, 0], xy[:, 1])
        a = np.degrees(np.arctan2(xy[:, 1], xy[:, 0])) % 90
        c = r < 1e-6; axm = ~c & (np.minimum(a, 90 - a) < 1); dg = ~c & ~axm
        t = np.linspace(0, 2 * np.pi, 400)
        for rr, col in ((r[axm].mean(), AXC), (r[dg].mean(), DGC)):
            ax.plot(rr * np.cos(t), rr * np.sin(t), color=col, lw=0.6, ls=(0, (3, 2)), alpha=0.7)
        ax.plot(xy[axm, 0], xy[axm, 1], "o", color=AXC, ms=5, mec="white", mew=0.8, label=r"axes, radius $\rho_+$")
        ax.plot(xy[dg, 0], xy[dg, 1], "s", color=DGC, ms=4.6, mec="white", mew=0.8, label=r"diagonals, radius $\rho_\times$")
        ax.plot(xy[c, 0], xy[c, 1], "o", color=INK, ms=5, mec="white", mew=0.8, label="centre")
        ax.set_xlim(-68, 68); ax.set_ylim(-68, 68); ax.set_aspect("equal"); tidy(ax)
        ax.set_title(title, fontsize=8, color=INK)
        ax.text(0, -64, f"$\\rho_+$ = {r[axm].mean():.2f} mm, $\\rho_\\times$ = {r[dg].mean():.2f} mm",
                ha="center", va="bottom", fontsize=6.3, color=INK2)
        ax.set_xlabel("x (mm)", fontsize=7, color=INK2)
    axs[0].set_ylabel("y (mm)", fontsize=7, color=INK2)
    h, l = axs[0].get_legend_handles_labels()
    fig.legend(h, l, loc="lower center", ncol=3, fontsize=6.5, frameon=False, handletextpad=0.3, columnspacing=1.6)
    fig.tight_layout(w_pad=1.5, rect=(0, 0.07, 1, 1))
    fig.savefig(os.path.join(FIG, "layouts.pdf")); plt.close(fig)

def fig2(focus_deg=17.9):  # one run of the changed method on the double cross, two polar plots
    fname, dl, _, _ = ARRAYS["double cross"]
    xy = pos(fname) / 1000.0
    x, y = xy[:, 0], xy[:, 1]; t0 = np.deg2rad(focus_deg)
    A1, seq, m0, stopped = grun(x, y, t0, dl)
    assert stopped
    K = steer(x, y, PHI)
    NF = 64 * M
    PF = np.linspace(0, 2 * np.pi, NF, endpoint=False); KF = steer(x, y, PF)
    A0 = np.conj(steer(x, y, t0)[:, 0])
    def levels(A):
        P = np.abs(A @ K) ** 2; Pf = np.abs(A @ KF) ** 2
        return 10 * np.log10(np.maximum(Pf / P.max(), 1e-12)), P, Pf
    # main lobe at the stop: the arc around the main peak on which the true pattern is above c - 2 dl
    _, P1, Pf1 = levels(A1)
    c = P1.max() / 100; k0 = 64 * m0; above = Pf1 > c - 2 * dl
    lo = hi = k0
    while above[(lo - 1) % NF] and (k0 - (lo - 1)) < NF: lo -= 1
    while above[(hi + 1) % NF] and (hi + 1 - k0) < NF: hi += 1
    arc = (2 * np.pi * lo / NF, 2 * np.pi * hi / NF)
    out = np.ones(NF, bool); out[np.arange(lo, hi + 1) % NF] = False
    worst_out = 10 * np.log10(Pf1[out].max() / P1.max())
    lv0, P0, _ = levels(A0)
    pk0 = fpeaks(P0); m00 = int(pk0[np.argmin(np.abs(np.angle(np.exp(1j * (PHI[pk0] - t0)))))])
    side0 = [m for m in pk0 if m not in (m00, (m00 - 1) % M, (m00 + 1) % M)]
    loud0 = 10 * np.log10(max(P0[m] for m in side0) / P0.max())
    phc = np.r_[PF, PF[0]]
    fig, axs = plt.subplots(1, 2, figsize=(6.5, 3.35), subplot_kw={"projection": "polar"})
    for ax, A, ttl in ((axs[0], A0, "initial weights (steered to the focus)"),
                       (axs[1], A1, f"after {len(seq)} corrections, when the method stops")):
        ax.set_theta_zero_location("E"); ax.set_theta_direction(1)
        ax.set_rlim(-40, 0); ax.set_rorigin(-40)
        ax.plot(np.linspace(0, 2 * np.pi, 400), np.full(400, -20.0), color=INK2, lw=0.7, ls=(0, (4, 2)), zorder=2)
        lv = levels(A)[0]
        ax.plot(phc, np.maximum(np.r_[lv, lv[0]], -40), color=AXC, lw=0.9, zorder=3)
        ax.set_rticks([-30, -20, -10, 0]); ax.set_yticklabels(["$-30$", "", "$-10$", "0 dB"]); ax.set_rlabel_position(230)
        ax.set_thetagrids(range(0, 360, 45), [f"{d}°" for d in range(0, 360, 45)])
        ax.tick_params(labelsize=6.5, colors=INK2, pad=1)
        ax.grid(color=GRIDC, lw=0.5); ax.set_axisbelow(True); ax.spines["polar"].set_color(GRIDC)
        ax.set_title(ttl, fontsize=7, color=INK, pad=12)
        ax.text(np.deg2rad(80), -19.3, "$-20$ dB", fontsize=6, color=INK2, ha="center", va="bottom")
    th = np.linspace(arc[0], arc[1], 300)
    axs[1].fill_between(th, -40, 0, color=SHADE, lw=0, zorder=0)
    axs[1].text(0.5 * (arc[0] + arc[1]), -31, "main\nlobe", ha="center", va="center", fontsize=6.3, color=INK2, zorder=6)
    axs[0].annotate("focus", xy=(t0, 0), xytext=(t0, 4.5), fontsize=6.5, color=INK2, ha="center", va="bottom",
                    textcoords="data", arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5), annotation_clip=False)
    for s in seq:
        axs[1].plot([PHI[s]] * 2, [-3.5, 0], color=DGC, lw=1.3, zorder=4, clip_on=False)
    groups = []                                   # corrections within 3 degrees share one label
    for k, s in enumerate(seq, 1):
        g = next((g for g in groups if abs(np.degrees(np.angle(np.exp(1j * (PHI[s] - PHI[g[0][1]]))))) < 3), None)
        if g is None: groups.append([(k, s)])
        else: g.append((k, s))
    for g in groups:
        a = np.angle(np.mean([np.exp(1j * PHI[s]) for _, s in g]))
        axs[1].text(a, -7.5, ",".join(str(k) for k, _ in g), fontsize=6, color=INK, ha="center", va="center", zorder=5)
    fig.tight_layout(w_pad=2.0)
    fig.savefig(os.path.join(FIG, "run_double_cross.pdf")); plt.close(fig)
    print(f"fig2 focus {focus_deg}: {len(seq)} corrections at", [round(float(np.degrees(PHI[s])), 1) for s in seq])
    print(f"  groups {[[k for k, _ in g] for g in groups]}")
    print(f"  initial loudest sidelobe {loud0:.2f} dB; main lobe arc {np.degrees(arc[0]):.1f}..{np.degrees(arc[1]):.1f} deg;"
          f" worst true level outside it {worst_out:.2f} dB; c-2dl at {10*np.log10((c - 2*dl)/P1.max()):.2f} dB")

def fig3():  # corrections used versus focus angle (first-index tie rule, floating point)
    foc = np.linspace(0, 360, 3601)[:-1]
    fig, axs = plt.subplots(2, 1, figsize=(6.5, 2.9), sharex=True)
    for ax, (name, (fname, dl, bound, col)) in zip(axs, ARRAYS.items()):
        q = pos(fname) / 1000.0
        n = []
        for f in foc:
            _, seq, _, stopped = grun(q[:, 0], q[:, 1], np.deg2rad(f), dl)
            n.append(len(seq) if stopped else np.nan)
        n = np.array(n)
        ax.plot(foc, n, ".", ms=1.2, color=col)
        ax.axhline(bound, color=INK2, lw=0.7, ls=(0, (4, 2)))
        ax.set_ylim(0, 32); ax.set_yticks([0, 5, 10, 15, 20, 25, 30]); tidy(ax)
        ax.text(0.995, 0.97, f"{name}, at most {int(np.nanmax(n))} corrections, mean {np.nanmean(n):.1f}",
                transform=ax.transAxes, ha="right", va="top", fontsize=7, color=INK)
        ax.text(2, bound + 0.5, f"bound of the theorem ({bound})", fontsize=6.5, color=INK2, va="bottom")
        ax.set_ylabel("corrections", fontsize=7, color=INK2)
        print(f"fig3 {name}: stopped {int(np.sum(~np.isnan(n)))}/{len(foc)}, max {int(np.nanmax(n))}, mean {np.nanmean(n):.2f}")
    axs[1].set_xlabel("focus angle (degrees)", fontsize=7, color=INK2); axs[1].set_xticks(range(0, 361, 45)); axs[1].set_xlim(0, 360)
    fig.tight_layout(h_pad=0.4)
    fig.savefig(os.path.join(FIG, "corrections_vs_focus.pdf")); plt.close(fig)

def fig4():  # schematic of the grid-cell argument (not to scale; the margin is exaggerated)
    c, dl = 1.0, 0.25
    f = lambda x: 4.0 * np.exp(-(x / 1.6) ** 2) + 0.76 * np.exp(-((x - 5.5) / 1.4) ** 2) + 0.04
    xs = np.linspace(0, 8.6, 1200); gx = np.arange(0, 9)
    fig, ax = plt.subplots(figsize=(6.5, 2.75))
    edge = xs[np.argmax(f(xs) < c - 2 * dl)]                       # end of the main lobe arc
    ax.axvspan(0, edge, color=SHADE, lw=0, zorder=0)
    for lev, ls, lab in ((c, (0, (5, 2)), "$c$  ($-20$ dB)"),
                         (c - dl, (0, (1.5, 1.5)), r"$c-\delta$  (threshold of the test)"),
                         (c - 2 * dl, (0, (5, 1.5, 1, 1.5)), r"$c-2\delta$  (edge of the main lobe)")):
        ax.axhline(lev, color=INK2, lw=0.8, ls=ls, zorder=1)
        ax.text(8.7, lev, lab, fontsize=6.5, color=INK2, va="center", ha="left")
    ax.plot(xs, f(xs), color=AXC, lw=1.1, zorder=3, label="true pattern")
    ax.plot(gx, f(gx), "o", color=INK, ms=3.6, mec="white", mew=0.6, zorder=4, label="samples at the grid points")
    for g in gx: ax.axvline(g, color=GRIDC, lw=0.5, zorder=0)
    s5, s6 = f(5), f(6); top = f(5.5); hi_s = max(s5, s6)
    ax.annotate("", xy=(6.35, hi_s + dl), xytext=(6.35, hi_s),
                arrowprops=dict(arrowstyle="<->", color=DGC, lw=0.8, shrinkA=0, shrinkB=0))
    ax.plot([6.0, 6.45], [hi_s, hi_s], color=DGC, lw=0.6); ax.plot([6.2, 6.45], [hi_s + dl, hi_s + dl], color=DGC, lw=0.6)
    ax.text(6.52, hi_s + dl / 2, r"at most $\delta$", fontsize=6.5, color=INK, va="center")
    ax.text(5.85, c + 0.06, "both samples at or below $c-\\delta$,\nso the top stays at or below $c$", fontsize=6.3,
            color=INK, ha="center", va="bottom")
    ax.text(0.12, 0.08, "main lobe\n(joined to the\nmain peak\nabove $c-2\\delta$)", fontsize=6.3, color=INK, ha="left", va="bottom")
    ax.annotate("above $c-\\delta$, so joined\nto the main peak", xy=(2.0, f(2)),
                xytext=(2.3, 1.3), fontsize=6.0, color=INK, ha="left", va="center",
                arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5, shrinkA=1, shrinkB=3))
    ax.set_xlim(0, 8.6); ax.set_ylim(0, 1.55)
    ax.set_xticks(gx); ax.set_xticklabels([f"$\\varphi_{{{k}}}$" for k in gx])
    ax.set_yticks([]); ax.set_xlabel("direction (spacing $h$ between grid points)", fontsize=7, color=INK2)
    ax.set_ylabel("power (not to scale)", fontsize=7, color=INK2)
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    ax.tick_params(colors=INK2, labelsize=7, length=2)
    ax.legend(loc="upper right", bbox_to_anchor=(1.0, 1.02), ncol=1, fontsize=6.5, frameon=False)
    fig.tight_layout(rect=(0, 0, 0.8, 1))
    fig.savefig(os.path.join(FIG, "cell_argument.pdf")); plt.close(fig)
    print(f"fig4 samples 5,6 = {s5:.3f}, {s6:.3f} (<= c - dl = {c - dl}); top {top:.3f} (<= c); "
          f"sample 2 = {f(2):.3f}, sample 3 = {f(3):.3f}; main-lobe edge x = {edge:.2f}")

if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or [1, 2, 3, 4]
    for k in which: {1: fig1, 2: fig2, 3: fig3, 4: fig4}[k]()
