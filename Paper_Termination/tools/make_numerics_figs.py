"""Figures for the section on numerical experiments, from Termination_Counterexample/gm_scan_{dc,ring}.csv
(the method of Definition 2.5 in floating point, margin from inequality (4) per geometry)."""
import os, csv, math, numpy as np, matplotlib
matplotlib.use("pdf"); import matplotlib.pyplot as plt
matplotlib.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans", "font.size": 8,
                            "mathtext.fontset": "dejavusans", "axes.linewidth": 0.6})
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TC = os.path.join(os.path.dirname(HERE), "Termination_Counterexample")
FIG = os.path.join(HERE, "figs")
INK, INK2, GRIDC = "#0b0b0b", "#52514e", "#e6e5e1"
ALL, SOME, NONE, ACC = "#2a78d6", "#a9c8ee", "#d9d8d4", "#eb6834"
B = dict(boxstyle="round,pad=0.25", fc="white", ec="none", alpha=0.92)

def colour(r):
    s, f = int(r["stopped"]), int(r["foci"])
    return ALL if s == f else (NONE if s == 0 else SOME)

def tidy(ax):
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    ax.tick_params(colors=INK2, labelsize=7, length=2); ax.grid(color=GRIDC, lw=0.5); ax.set_axisbelow(True)

def legend(ax, loc, fig=None):
    for c, lab in ((ALL, "stops at every focus angle tried"), (SOME, "stops at some focus angles only"), (NONE, "never stops")):
        ax.plot([], [], "s", ms=5, color=c, label=lab)
    if fig is None:
        ax.legend(loc=loc, fontsize=6.5, frameon=True, framealpha=0.95, edgecolor="none", handletextpad=0.3)
    else:
        h, l = ax.get_legend_handles_labels()
        fig.legend(h, l, loc="lower center", ncol=4, fontsize=6.5, frameon=False, handletextpad=0.3, columnspacing=1.2)

# --- double-cross family
rows = list(csv.DictReader(open(os.path.join(TC, "gm_scan_dc.csv"))))
fig, ax = plt.subplots(figsize=(5.2, 4.7))
for r in rows:
    ax.plot(float(r["ra"]), float(r["rd"]), "s", ms=3.2, color=colour(r), mec="none", zorder=2)
t = np.array([0.18, 1.22]); ax.plot(t, t, color=INK2, lw=0.7, ls=(0, (4, 2)), zorder=3)
ax.plot(0.4221, 0.5540, "D", ms=7, color=ACC, mec="white", mew=0.7, zorder=5)
ax.annotate("double cross", xy=(0.4221, 0.554), xytext=(0.62, 0.95), fontsize=7, color=INK, bbox=B, zorder=6,
            arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5))
ax.plot(0.488, 0.488, "o", ms=7, color=INK, mec="white", mew=0.7, zorder=5)
ax.annotate("octagon", xy=(0.488, 0.488), xytext=(0.85, 0.42), fontsize=7, color=INK, bbox=B, zorder=6,
            arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5))
ax.plot([], [], color=INK2, lw=0.7, ls=(0, (4, 2)), label="equal radii (centre + 8 on one ring)")
ax.set_xlim(0.18, 1.22); ax.set_ylim(0.18, 1.22); ax.set_aspect("equal")
ax.set_xlabel("radius of the 4 axis elements (wavelengths)", fontsize=7.5, color=INK2)
ax.set_ylabel("radius of the 4 diagonal elements (wavelengths)", fontsize=7.5, color=INK2)
tidy(ax); legend(ax, "upper right")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "numerics_double_cross.pdf")); plt.close(fig)
ok = [r for r in rows if r["stopped"] == r["foci"]]
print("dc: all-stop", len(ok), "of", len(rows), "| some", sum(0 < int(r["stopped"]) < int(r["foci"]) for r in rows),
      "| max corr", max(int(r["max_corr"]) for r in ok), "| min beam", round(min(float(r["min_beam_dB"]) for r in ok), 1))
for rd in (0.55, 0.488):
    pts = sorted((float(r["ra"]), r["stopped"] == r["foci"]) for r in rows if abs(float(r["rd"]) - rd) < 0.013)
    print(f"  rd~{rd}: all-stop ra up to", max(a for a, s in pts if s and all(s2 for a2, s2 in pts if a2 <= a)))
diag = sorted((float(r["ra"]), r["stopped"] == r["foci"]) for r in rows if r["ra"] == r["rd"])
print("  diagonal: all-stop up to", max(a for a, s in diag if s and all(s2 for a2, s2 in diag if a2 <= a)))

# --- rings
rows = list(csv.DictReader(open(os.path.join(TC, "gm_scan_ring.csv"))))
fig, axs = plt.subplots(1, 2, figsize=(6.5, 3.6), sharey=True)
Ls = {"ring": sorted({int(r["L"]) for r in rows if r["family"] == "ring"}),
      "centre+ring": sorted({int(r["L"]) for r in rows if r["family"] == "centre+ring"})}
for ax, fam, title in ((axs[0], "ring", "plain ring"), (axs[1], "centre+ring", "centre element + ring")):
    pos = {L: i for i, L in enumerate(Ls[fam])}
    for r in rows:
        if r["family"] != fam: continue
        n = int(r["L"]) if fam == "ring" else int(r["L"]) - 1
        ax.plot(pos[int(r["L"])], float(r["spacing_lam"]) * n / (2 * math.pi), "s", ms=3.0, color=colour(r), mec="none", zorder=2)
    for rr in (0.38, 0.62, 0.84):                    # the failure radii
        ax.axhline(rr, color=ACC, lw=0.8, ls=(0, (3, 2)), zorder=3)
    ax.set_xticks(range(len(Ls[fam]))); ax.set_xticklabels([str(L) for L in Ls[fam]], fontsize=6)
    ax.set_ylim(0, 2.6); ax.set_xlim(-0.6, len(Ls[fam]) - 0.4)
    ax.set_title(title, fontsize=8, color=INK); tidy(ax)
    ax.set_xlabel("number of elements" + (", centre included" if fam != "ring" else ""), fontsize=7, color=INK2)
axs[0].set_ylabel("radius of the ring (wavelengths)", fontsize=7, color=INK2)
o = Ls["centre+ring"].index(9)
axs[1].plot(o, 0.488, "o", ms=6.5, color=INK, mec="white", mew=0.7, zorder=5)
axs[1].annotate("octagon", xy=(o, 0.488), xytext=(o - 3.5, 1.9), fontsize=7, color=INK, bbox=B, zorder=6,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5))
axs[0].plot([], [], color=ACC, lw=0.8, ls=(0, (3, 2)), label="radius 0.38λ, 0.62λ, 0.84λ")
legend(axs[0], None, fig)
fig.tight_layout(w_pad=1.0, rect=(0, 0.07, 1, 1)); fig.savefig(os.path.join(FIG, "numerics_rings.pdf")); plt.close(fig)
ok = [r for r in rows if r["stopped"] == r["foci"]]
print("rings: all-stop", len(ok), "of", len(rows), "| max corr", max(int(r["max_corr"]) for r in ok),
      "| min beam", round(min(float(r["min_beam_dB"]) for r in ok), 1))
for L in (20, 24, 32):
    rs = [r for r in rows if int(r["L"]) == L and r["family"] == "ring"]
    print(f"  ring {L}: all-stop at {sum(r['stopped'] == r['foci'] for r in rs)} of {len(rs)} spacings; margin/(N^2/100) {min(float(r['margin_rel']) for r in rs):.2f}..{max(float(r['margin_rel']) for r in rs):.2f}")
