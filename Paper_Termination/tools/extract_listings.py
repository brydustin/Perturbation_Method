"""Copy Isabelle text verbatim from the theory sources into listings/*.thy for \\lstinputlisting.
Each snippet is a top-level command (or a range of them) taken from the checked sources; 'stmt'
keeps only the statement of a lemma.  Prints the Isabelle symbols used, to check the listings style."""
import os, re, sys
I = os.path.expanduser("~/Desktop/Matlab_UH_Project/Proof/Isabelle")
OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "listings")
TOP = re.compile(r"^(definition|lemma|theorem|corollary|lemmas|primrec|fun|function|abbreviation|text|section|subsection|"
                 r"end|zstore|program|ML|declare|instantiation|lemma_def|context|method_setup|record|datatype)\b")
PROOF = re.compile(r"^\s*(proof|by|apply|unfolding|using|done)\b")

def block(path, start, mode="full", until=None, strip_text=True):
    L = open(os.path.join(I, path), encoding="utf-8").read().split("\n")
    i = next(k for k, l in enumerate(L) if re.match(start, l))
    j = i + 1
    while j < len(L):
        l = L[j]
        if until is not None:
            if re.match(until, l): break
        elif TOP.match(l): break
        j += 1
    out = L[i:j]
    if strip_text:  # drop text blocks inside a range
        res, skip = [], False
        for l in out:
            if re.match(r"^text\b", l): skip = not l.rstrip().endswith("\\<close>")
            elif skip: skip = not l.rstrip().endswith("\\<close>")
            else: res.append(l)
        out = res
    if mode == "stmt":
        k = next((n for n, l in enumerate(out) if n > 0 and PROOF.match(l)), len(out))
        out = out[:k]
    while out and not out[-1].strip(): out.pop()
    return "\n".join(out) + "\n"

S = {
 # the method
 "basics": ("Perturbative_Basics.thy", r"^definition kw", "full", r"^lemma cmod_steer"),
 "corr_null": ("Perturbative_Basics.thy", r"^lemma patt_corr_self", "stmt", None),
 "rows": ("Perturbative_Basics.thy", r"^primrec rows", "full", r"^lemma patt_corr:"),
 "rows_lemma": ("Perturbative_Basics.thy", r"^lemma patt_exc_rows", "stmt", None),
 "idx": ("Perturbative_Basics.thy", r"^definition prev_idx", "full", r"^definition is_peak"),
 "sqmax": ("Algorithm.thy", r"^definition sqmax", "full", None),
 "cdist": ("Algorithm.thy", r"^definition cdist", "full", None),
 "in_band": ("Algorithm.thy", r"^definition in_band", "full", None),
 "sel": ("Algorithm.thy", r"^definition sel\b", "full", None),
 "tie_rule": ("Algorithm.thy", r"^definition tie_rule", "full", None),
 "g_method": ("Guarantee/G_Method.thy", r"^definition is_fpeak", "full", r"^lemma finite_fpeaks"),
 # the main theorem
 "gdc_final": ("Pieces_G/Final/GDouble_Cross_Final.thy", r"^theorem gdouble_cross_stops_no_band", "full", r"^ML"),
 "goc_final": ("Pieces_GOct/Final/GOctagon_Final.thy", r"^theorem goctagon_stops_no_band", "full", r"^ML"),
 # the program and the triple
 "g_perturb": ("Hoare/GUTP/GPerturbative_UTP.thy", r"^program gperturb\b", "full", None),
 "gdc_triple": ("Hoare/GUTP/Double_Cross/GDouble_Cross_UTP.thy", r"^theorem gdouble_cross_correct", "full", r"^ML"),
 "goc_triple": ("Hoare/GUTP/Octagon/GOctagon_UTP.thy", r"^theorem goctagon_correct", "full", r"^ML"),
 # part A, termination
 "sq_rows": ("Taylor_Enclosure.thy", r"^lemma sq_exc_SS", "stmt", None),
 "grun_exc": ("GChecker/GC_Search.thy", r"^lemma grun_exc", "stmt", None),
 "taylor": ("Taylor_Enclosure.thy", r"^theorem SS_taylor", "stmt", None),
 "hc": ("Taylor_Enclosure.thy", r"^definition Bc", "full", r"^lemma norm_FF:"),
 "gc_classify": ("GChecker/GC_Classify.thy", r"^definition PPg", "full", r"^lemma PPg_lt"),
 "gc_terminal_sound": ("GChecker/GC_Classify.thy", r"^lemma gterminal_sound", "stmt", None),
 "gc_sel_cand": ("GChecker/GC_Classify.thy", r"^lemma gsel_cand", "stmt", None),
 "gverify": ("GChecker/GC_Search.thy", r"^fun gverify", "full", None),
 "gverify_sound": ("GChecker/GC_Search.thy", r"^theorem gverify_sound", "stmt", None),
 "gc_sector": ("GChecker/GC_Exec.thy", r"^definition gcheck_sector", "full", None),
 "gc_check": ("GChecker/GC_Exec.thy", r"^theorem gcheck_sector_sound", "stmt", None),
 "gc_transport": ("GChecker/GC_Symmetry.thy", r"^theorem gall_rules_transport", "stmt", None),
 "gdc_stops": ("GChecker/GC_Double_Cross.thy", r"^definition gdc_stops", "full", None),
 "gdc_stops_all": ("GChecker/GC_Double_Cross.thy", r"^theorem gdc_stops_all", "stmt", None),
 "gdc_sub": ("Pieces_G/Tables/GDC_Tables.thy", r"^definition gdc_sub", "full", None),
 "gdc_piece": ("Pieces_G/S0/GDCX_nc_000.thy", r"^lemma gdc_nc_0000", "full", None),
 # part B, the level at the stop
 "g_walk": ("Guarantee/G_Discrete.thy", r"^theorem walk_to_main", "stmt", None),
 "g_chord": ("Guarantee/G_Chord.thy", r"^theorem chord_max", "stmt", None),
 "g_pw": ("Guarantee/G_Pattern.thy", r"^definition pw", "full", None),
 "g_cell": ("Guarantee/G_Pattern.thy", r"^theorem pw_cell_max", "stmt", None),
 "g_nrm": ("Guarantee/G_Pattern.thy", r"^lemma nrm_corr", "stmt", None),
 "g_hc": ("Guarantee/G_Pattern.thy", r"^theorem Hc_le_norm", "stmt", None),
 "gdc_gam": ("GChecker/GC_Double_Cross.thy", r"^lemma dc_gam", "stmt", None),
 "gdc_dl": ("GChecker/GC_Double_Cross.thy", r"^lemma dc_dl_ok", "stmt", None),
 "g_guarantee": ("Guarantee/G_Guarantee.thy", r"^theorem guarantee_at_stop", "stmt", None),
 "g_no_band": ("Guarantee/G_Guarantee.thy", r"^corollary guarantee_no_band", "stmt", None),
 "g_run": ("Guarantee/G_Guarantee.thy", r"^theorem gstops_guarantee", "stmt", None),
 # the positions
 "dc_pos": ("Double_Cross.thy", r"^definition double_cross_pos", "full", None),
 "oc_pos": ("GChecker/GC_Octagon.thy", r"^definition octagon_d4_pos", "full", None),
}
syms = set()
for name, (path, start, mode, until) in S.items():
    txt = block(path, start, mode, until)
    syms |= set(re.findall(r"\\<[^>]*>", txt))
    open(os.path.join(OUT, name + ".thy"), "w", encoding="utf-8").write(txt)
stale = [f for f in os.listdir(OUT) if f.endswith(".thy") and f[:-4] not in S]
for f in stale: os.remove(os.path.join(OUT, f))
print(len(S), "listings;", len(stale), "stale removed;", "symbols:", " ".join(sorted(syms)))
