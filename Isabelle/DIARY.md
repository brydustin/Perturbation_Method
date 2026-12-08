# Isabelle/HOL formalisation of the termination results — diary

Started 2026-11-03. Target: formalise exact_arithmetic_proofs.pdf (Parts A, B, C) in Isabelle2026.
Session Perturbative_Termination (parent HOL-Analysis). Check one theory: tools/chk.sh THEORY.

## Plan
1. Perturbative_Basics: steering vectors, patterns, grid, corrections, rows lemma, projection lemma, peaks.
2. Part A derivative/Taylor lemmas; circular distance; symmetry (double cross specific).
3. Interval model (HOL-Library.Interval_Float), Taylor cos/sin enclosure.
4. Checker (executable) + soundness; run by code generation.
5. Part C: certificate lemmas, Cholesky lemma, executable verification of F1-F4.

## Findings

## 2026-11-03
- Perturbative_Basics.thy green (Lemmas 2.1, 2.2, 2.6).
- Taylor_Enclosure.thy green (Lemmas 2.3, 2.4): proved via has_vector_derivative of complex-valued
  functions and has_derivative_inner; the sharp constant H = 2(D^2 + B E) comes out exactly as in the paper.
- Traps: `algebra` needs typed variables (generic sort fails silently); `simp add: abs_div_pos` loops;
  `has_field_derivative_def` uses `(*) D`, not `λh. h * D`; pgrep -f with a pattern that appears in the
  calling shell kills the shell (use `[p]attern` trick).
- Algorithm.thy green (Lemma 2.5, Definitions 1.1/1.2 as sets + run). Trap: metis with Max_in/Max_ge hangs; sel_nonempty proved by explicit Max_in/Max_ge steps.
- Interval_Model.thy and Node_Enclosure.thy green: complex intervals over HOL-Library.Interval_Float + HOL-Decision_Procs.Approximation_Bounds (verified cos, sqrt, pi; sin as cos(x-pi/2)); rows and curvature bounds enclosed. Trap: simp_all rewrites summands (r*(a *R z) -> -(…)) and breaks syntactic matches with interval definitions; prove element inclusions by intro with 'simp only: nth_map' instead. 'Hc' is a constant: don't reuse as a variable name.
- Sector_Bounds.thy green (E2, E3, E4: per-sector bounds on S, on neighbour differences, and on the circular
  distance via cdist = min(|w|, |w-2pi|, |w+2pi|) for |w| <= 2pi). Classify.thy drafted (index sets +
  soundness lemmas 5.1/5.2); checking it. Traps: `EX` and `term` are keywords/binders (parse errors look
  like hangs); `auto simp: PP_def` on big definitions runs for minutes (use `blast dest: PP_lt`);
  `by (simp ...) linarith` fails with "No subgoals" when simp finishes — use `(simp ...; linarith)`.
- Workflow: ROOT lists only green theories; the heap is rebuilt with -b after each; in-progress theories are
  checked as drafts against the heap (tools/chk.sh) so each check costs about a minute.
- Classify.thy and Search.thy green: the abstract interval checker is verified end to end (Lemmas 5.1, 5.2, Prop 6.2). Trap:  and  on goals mentioning the big set comprehensions can run for minutes — use explicit CollectI/imageE/mem_Collect_eq steps; context abbreviations export as global constants.
- Classify.thy and Search.thy green: the abstract interval checker is verified end to end (Lemmas 5.1, 5.2,
  Prop 6.2). Trap: obtain/simp on goals with the big set comprehensions can run for minutes; use explicit
  CollectI/imageE/mem_Collect_eq steps. Context abbreviations export as global constants (Classify.c).
- Executable version: the abstract `verify` recomputes rows and trig per use; the implementation must thread
  memoised lists (kernel, rows, curvature bounds, per-node c0) and be proved equal to `verify`.
- Exec_Node, Exec_Impl, Exec_Search green: executable list-based checker proved equal to the abstract one;
  check_sector_sound is the end-to-end theorem. Traps: `term` as a fact name is a keyword; exported context
  abbreviations (R, Hb, S, SQ, c, nd) clash with later variable names; `List.member` is now code-only.
- Executable performance: the library's float/interval code is slow (comparisons via rounded addition,
  rounding via a linear bitlen, pi recomputed per use). Fixed with proved code equations (Fast_Code.thy),
  exact complex arithmetic with rounding only at row storage, square-root-free curvature bound, memoised
  constants. A memoised constant defined through the routed function creates a cycle (silent hang).
- Symmetry.thy green (generic transport: a permutation of the elements, a bijection of the grid and an angle
  map with H1-H4 carry every tie rule's run across; all_rules_transport). Double_Cross_Symmetry.thy green:
  rotation by +-pi/2 and the diagonal reflection instantiated for the double cross (positions as exact
  dyadic floats), reduction of every real focus angle to [0, pi/4] (dc_stops_all), and
  double_cross_terminates: uniform sector checks [k 2^e, (k+1) 2^e], k < n, with n 2^e >= pi/4 give
  termination for every focus angle and every tie rule. Traps: presburger breaks down (or hangs) on nat
  goals with two `mod 1000`; use if-based grid maps and `by eval` over `\<forall>m<M`; simp turns the case
  `j = 1` into `j = Suc 0`, so position simp rules need a `Suc 0` variant; `c` is an exported abbreviation.
- Circular array (Part C) in Isabelle: Circular_Floor.thy green proves the certificate inequality (C.1),
  the norm bound from a Cholesky-type factor with an entrywise residual (C.2: (s2-delta)|c|^2 <= sum_Q |F|^2
  whenever row/column sums of |G - L L^T - s2 I| are <= delta; no singular values needed) and the floor
  theorem floor_from_certificates (maxAll c <= K maxQ c). Circular_Data.thy holds the certificates (both
  signs, weights rounded to 24-bit mantissas, so no reflection lemma is needed) and the double-precision
  Cholesky factors. Circular_Check.thy green: executable circ_check with circ_check_sound. Traps: simp on
  goals with [0..<64] or abs_interval unfolds everything and overflows the stack (use bspec and explicit
  nth equations); negative Float mantissas need parentheses in generated theory text.
- 2026-11-05 03:19: double-cross pieces build GREEN (BUILD EXIT 0, 10 h 15 min wall, 6,464 pieces, 404
  sectors, 0 failures). DCX_Final.Double_Cross_Final proves double_cross_stops_band30 and
  double_cross_stops_no_band: `tie_rule tm ts ⟹ stops_within dcp 9 band tm ts t 20`. Oracles:
  Code_Generator.holds (computation_check) and Code_Generator.holds_by_evaluation (eval), the two entry points
  of code-generator evaluation. Read theory output with `isabelle build_log -v -U -M oracles DCX_Final`.
- 2026-11-05 04:02: Hoare/ GREEN. Perturbative_Hoare.perturb_hoare is a total-correctness HOL-Hoare triple
  `[True] prog [Q]` for the MATLAB loop (no Max_iter; every grid scan a WHILE with variant M - k; outer
  variant D - n, n < D by busy_less). Assumes stops_within p N band tm ts t D; Q: w = run n, n <= D,
  m0 = tm (mains), every non-main peak outside the band <= -20 dB. No oracles. Double_Cross_Hoare:
  double_cross_hoare_band30 / _no_band (D = 20, assume tie_rule); oracles = code-generator evaluation only.
  Proof: `vcg_tc; (simp (no_asm) only: c0_lam corr_lam sq_patt)?; (clarsimp simp: scan_simps ...)?` and
  one rule for the exit VC. Traps: Classify's exported abbreviation `c` captures `c` in lemma statements
  (renamed w); simp turns k + 1 into Suc k and -20 < 10 * x into - 2 < x, so the scan invariants use
  opaque below/max_below/min_below/agrees with Suc lemmas, and the dB fold lemma is stated in the
  simplified form; clarsimp's hypsubst removes the program variables; linarith ran out of stack on a
  log iff (simp works); powr_minus + divide_inverse loops (use powr_neg_numeral); two sessions need two
  directories; a target session built without -b keeps no heap (DCX_Final rebuilt, 8 min).

## 2026-11-05 10:15 — UTP (ITree) triple replaces the HOL-Hoare one

- User wanted ITree/UTP-style triples (as in Verified Numerical Methods), not HOL-Hoare; HOL-Hoare
  theories deleted at the user's request (copy in the session scratchpad, removed_hol_hoare/).
- ITree_VCG ported to Isabelle2026: ~/Desktop/Academic/Isabelle_Stuff/IsabelleUTP_2026 (build.sh,
  PATCHES.md): upstream Optics/Z_Toolkit/Shallow_Expressions(+Z) + ITree stack, patched for the
  {verbose} Specification API, add_fun, del_proc, alethe_sko_ex'. AFP 2026 Optics lacks prism_matches.
- Hoare/ROOT: Perturbative_UTP_Base (ITree_VCG on Perturbative_Termination), Perturbative_UTP
  (Perturbative_Scans + Perturbative_UTP: programs scan/perturb/perturb_ann, perturb_ann_correct,
  perturb_correct; no oracles; vcg ~4.5 min), Double_Cross_UTP (double_cross_band30/no_band, n <= 20;
  oracles = code generator only; 6:43). Build: tools/build_utp.sh; jEdit: tools/jedit_utp.sh.
- Traps: literal_variables is on after ITree_VCG -> generic rule statements need
  [[literal_variables = false]]; vcg stops at `while ;; rest` -> rule thl_while_seq (prestate);
  unfold program defs, then simp only: prod.case kcomp_assoc before vcg; vcg's fun_eq_iff makes
  pointwise hyps -> simp only: fun_eq_iff [symmetric]; ITree `run` shadows ours (Algorithm.run);
  zstore needs default instances (real, complex, fun); field names become constants (no free n, k, w
  in later lemmas).

## 2026-11-05 10:43 — octagon pieces launched (near-octagon dropped by the user)

- Octagon defined with exact D4 symmetry (Pieces_Oct/Tables/Octagon_Symmetry.thy, ocd_q): axis +-a,
  a = double(0.0488); diagonal (+-b, +-b), b = double nearest a/sqrt 2 = 1243238886477031*2^-55; element
  order of the double cross; symmetry argument copied from Double_Cross_Symmetry (names *_oc / oc_*).
  checker/octagon.txt (old residues 1e-18) is NOT exactly symmetric, hence the new positions.
- C++ checker on octagon_d4.txt over [0,45]: CERTIFIED, D = 10, both bands, 80,681 nodes (DC 162,467).
- tools/gen_pieces_oct.py OUT D -> Pieces_Oct (OC_Tables = DC_Tables + Octagon_Symmetry/OC_Tables/OC_Split,
  OCX_0..23, OCX_Final: octagon_stops_band30/no_band, stops_within ocp 9 _ tm ts t 10). Mock (sorry) green.
- Real run: `isabelle build -d . -d Pieces -d Pieces_Oct -j 1 -o threads=10 -v OCX_Final`
  > logs/oct_pieces_build.log, progress logs/oct_progress.log, started 10:43; first pieces ~9 s.
- Trap: Double_Cross.thy already defines oc_q (old octagon) -> name clash; renamed ours ocd_q.
- 2026-11-05 15:59: octagon pieces build GREEN (BUILD EXIT 0, 5 h 17 min wall, 6,464 pieces, 0 failures).
  OCX_Final.Octagon_Final proves octagon_stops_band30 and octagon_stops_no_band:
  `tie_rule tm ts ⟹ stops_within ocp 9 band tm ts t 10`. Oracles: Code_Generator.holds,
  Code_Generator.holds_by_evaluation (same as the double cross). OCX_Final built without -b: no heap kept.

## 2026-11-05 — paper

- Proof/Paper_Termination/paper.tex (amsart, 22 pp): method, stopping condition, Theorems 1-4, proofs,
  listings copied verbatim by tools/extract_listings.py, figures by tools/make_figs.py. Proofread against
  the sources 14:10 (K bounds stated as 0.1614 K <= 1; verify splits unless exactly one candidate;
  reproduction commands need -b). Mosier reference still a placeholder (MosierTODO in refs.bib).
- 2026-11-05 16:15: Octagon_UTP GREEN (octagon_band30 / octagon_no_band: H[True] perturb (ocp, ...) [..., n <= 10, ...];
  oracles = code generator only; 6:05, plus 8:21 to rebuild OCX_Final, whose heap the -b-less build had not kept).
  Paper listings re-extracted: identical to the checked sources.

## 2026-11-05 — what the stop means (user question)
- NOT proved: "pattern below -20 dB everywhere at the stop". Only (I): strict grid peaks outside band, except m0.
- Simulation (scratchpad cont/cont_split*.py; 4501 foci in [0,pi/4] + bisection at sequence changes, 64x fine grid):
  - just outside the 30 deg band the stopped pattern is -4.5..-2.3 dB (DC), -4.0..-2.7 dB (oct): main lobe flank; (S) fails.
  - flat tops (two equal adjacent samples => no strict peak): DC 82 stops, missed sidelobe -20.0..-5.2 dB
    (t ~ 0.312 deg stops after 0 corrections at -5.2 dB); octagon 15 stops, -19.5..-15.2 dB.
  - between samples: DC 8 stops with true peak above -20 dB by <= 0.0004 dB; octagon none found.
- Paper: abstract, intro (method sentence, Hoare bullet, new "What stopping means" paragraph), §3 "The grid",
  new §3.4 "What the test does not see", §8 bullet, conclusion. Backup: scratchpad/paper_before_unseen.tex.
- Open: user to decide whether to change the test (count flat tops, margin or off-grid check) and prove the
  sidelobe guarantee.
- Proposed fix (not adopted yet): count the first point of a flat top as a peak, and lower the threshold by
  delta = H h^2/8, H = 2N^2(kR + 2k^2R^2) (|P''| bound from ||w|| <= sqrt N), DC: H = 4490, delta = 0.0222.
  Then stop => true pattern <= max/100 outside the main stretch +- one cell (run lemma + chord/parabola bound);
  general, no computation. Simulation (scratchpad cont/modified.py, DC no band, 6019 foci incl. 1518 at
  sequence changes): stops within 19, worst off-grid outside main lobe -20.195 dB, grid margin 0.19-0.34 dB.

## 2026-11-05 21:56 — Sidelobe_Guarantee green (no oracles)
New session Guarantee/ (parent Perturbative_Termination; old theories untouched). Build:
`Isabelle2026/bin/isabelle build -b -d . -d Guarantee Sidelobe_Guarantee` (13 s). Quick check of one theory:
`isabelle process_theories -d . -D Guarantee -l Perturbative_Termination -o parallel_proofs=0 -O THY`.
- G_Chord: |f''| <= K => f <= max(ends) + K(b-a)^2/8 and f >= min(ends) - K(b-a)^2/8 (convexity of f - chord - parabola).
- G_Pattern: pw = true squared pattern at every real direction; |pw''| <= Hc (reuses Taylor_Enclosure via
  cnj patt = FF (cnj c)); lifts of grid points; corrections are orthogonal projections (nrm_corr);
  Hc <= 2 N^2 (G + 2G^2) when nrm <= N.
- G_Method: changed method. Peak = >= both neighbours and > one (symmetric; catches flat tops); the
  main peak's two neighbours are excluded with it (a flat main top has two peaks); threshold
  sqmax/100 - dl. grun, gstops_within; nrm_grun <= N.
- G_Discrete (Fact 1): walk_to_main: at a stop every sample above the lowered threshold is joined, through
  neighbouring samples above it, to the main peak or to a peak inside the band.
- G_Guarantee: guarantee_at_stop / guarantee_no_band / grun_guarantee / gstops_guarantee: every direction
  where the true pattern is > sqmax/100 is joined to the main peak (or a peak in the band) by an arc on
  which the true pattern stays > sqmax/100 - 2 dl. Needs dl >= 2N^2(G + 2G^2) h^2/8.
Next: termination of the changed method (new checker beside the old one; old proofs kept).

## 2026-11-05 late — Guarantee_Checker (termination of the changed method), in progress
Session GChecker/ (Guarantee_Checker = Sidelobe_Guarantee + ...), build `-d . -d Guarantee -d GChecker`.
- GC_Classify: PPg (>= both, via upper DP/DN >= 0), PMg, run_okg/EXCg, USg, THg = lower TH - dlf (exact float),
  gterminal, LLg (certainly eligible: CP, CO, not PMg at k, prev k, next k), gcand; gterminal_sound, gsel_cand.
- GC_Search: gcorrs, grun_exc, gcands, gverify, gverify_sound.  GC_Exec: list versions, gverify_impl_eq,
  gcheck_sector, gcheck_sector_sound.  GC_Symmetry: gall_rules_transport (same H1-H4 as Symmetry).
- GC_Double_Cross: gdc_stops_all, gdc_terminates, dc_dlf = Float 23 (-10) = 23/1024, dc_gam (G = 7/2),
  dc_dl_ok, gdc_guarantee.  GC_Octagon (copy of Octagon_Symmetry's positions/H-lemmas): oc_dlf = 9/512, G = 3.067.
- Traps: context abbreviations leak as constants (Classify: c S; Exec_Impl: R Hb nd Xc; mine now
  `abbreviation (input)`); a name `dl` clashed; `fix k :: nat` needed in split proofs.
- Pieces: tools/gen_gpieces.py dc|oc OUT DMAX BANDS [mock]; templates tools/G{DC,OC}_{Tables.thy,Split_body}.in.
  Plan: DMAX 26, no band first (clean guarantee); logs/gsector_progress.log, logs/goct_progress.log.
- Simulation of the changed method (tools/sim/sim_changed.py, first-index rule): DC <= 19 corrections, worst true
  pattern off the main lobe -20.197 dB; octagon <= 8, -20.169 dB.
- Paper §3.4 numbers (original method): tools/sim/flat_tops.py dc|oct (recreated; the scratchpad copy is gone).
- 22:48 pilot (GPilot/, 6 pieces incl. the 4 slowest old ones): all pass with DMAX 26; 539/430/370/338/325/8 s
  vs old 713/693/572/495/453/8 s.  22:50 full run started:
  `isabelle build -b -d . -d Guarantee -d GChecker -d Pieces_G -j 1 -o threads=10 GDCX_Final` (logs/gdc_pieces_build.log).
- 2026-11-06 05:33 GDCX_Final GREEN: 3232/3232 pieces, 0 FAILED, 6:44:40 elapsed (piece time 211010 s, max 731 s).
  Oracles: Code_Generator.holds, Code_Generator.holds_by_evaluation (as for the old theorems).
  gdouble_cross_stops_no_band: changed method stops within 26, every focus, every tie rule, no band;
  gdouble_cross_sidelobes_no_band: guarantee at the stop.  05:35 octagon run started (Pieces_GOct, DMAX 14):
  `isabelle build -b -d . -d Guarantee -d GChecker -d Pieces_G -d Pieces_GOct -j 1 -o threads=10 GOCX_Final`.
- 2026-11-06 08:48 GOCX_Final GREEN: 3232/3232 pieces, 0 FAILED, 3:13:52 elapsed (piece time 98755 s, max 287 s).
  Oracles: Code_Generator.holds, Code_Generator.holds_by_evaluation.  goctagon_stops_no_band (within 14),
  goctagon_sidelobes_no_band.  The changed method is now fully verified for both arrays without a band.

## 2026-11-06 Paper restructured around the changed method

- Paper_Termination/paper.tex now presents only the changed method: one main theorem (stops within
  26/14 corrections; level at every real direction outside the main lobe). Old Theorems 1-4 (original
  method termination, circular floor, Hoare triple) are out of the paper; their Isabelle theories are
  untouched. Backup of the previous text: Paper_Termination/paper_before_restructure.tex (git-ignored).
- New Section 5 "The proof of the main theorem, end to end": Part A (A1 rows, A2 Taylor, A3 one node,
  A4 search, A5 computation, A6 symmetry) and Part B (B1 grid points, B2 between grid points, B3 every
  direction), with a table of steps and Isabelle names, and a schematic of the cell argument (Fig. 4).
- tools/make_figs.py simulates the changed method (fpeaks, threshold max/100 - dl, m0 +- 1 excluded,
  first-index ties). DC focus 17.9 deg: same 10 corrections as the original method; main lobe arc
  -52.5..85.7 deg, worst outside -20.34 dB. 3600 foci: DC max 19 (mean 9.17), octagon max 8 (6.22).
- tools/extract_listings.py now extracts the G* theories (42 listings) and deletes unused listing files.
- Hoare/UTP/Perturbative_UTP.thy: perturb_ann_is_perturb reformatted (name on its own line) for the
  listing; Perturbative_UTP rebuilt green (5 min).
- Same day, later: the motivation section ("why the test had to change", usual-test simulations) and every
  mention of the usual test were removed at the user's request; "changed method" is now just "the method".
  22 pages; sections Intro, Method, Main theorem, Proof end to end, Part A, Part B, Related, Limits, Conclusion.
- Paper: added Sec. 2.2 "How to read the Isabelle text" + Table 2 (paper notation vs Isabelle names) and a
  bridging sentence for every name in every listing (audit script: all listing-defined names now mentioned
  in prose). 25 pages.
- Circular-array spacing sweep (Termination_Counterexample/sweep_spacing.py -> sweep_spacing.csv, 546 cases,
  usual test, bands 20/30/45, foci on an element and between): the method stops iff spacing d = 2 pi r / L is
  at most about 0.55 lam (L=16), 0.55-0.70 (24-32), 0.75 (48), 0.80 (64), 0.85 (96-128); beyond that the LP
  best level is above -20 dB and the run never stops (or stops by underflow). 20 marginal cases (best -20..-23.6
  dB) feasible but never met in 20000 corrections.
- Paper Sec. 7 "Which arrays stop, numerically" (no proofs): Termination_Counterexample/gm_core.py simulates
  the paper's method (flat-top peaks, margin from (4) per geometry, no band); gm_scan.py dc|ring ->
  gm_scan_{dc,ring}.csv; figures by Paper_Termination/tools/make_numerics_figs.py. Findings: DC family stops
  for radii < ~0.5 lam (paper DC 0.13 lam inside the edge, octagon 0.06); ragged edge; ring failures on
  circles of radius ~0.38/0.62/0.84 lam (stopping not monotone in spacing); rings of 20+ almost never stop.
  Bug fixed on the way: a vanished pattern (no peaks) had been counted as a stop.
- Two versions of the paper: paper.tex (18 pp) = informal proof + only the Isabelle statement of Theorem 1
  (Listings 1-2), no other listings, no name table, no "Part B in Isabelle", Sec. 5 "The interval checker"
  in prose; paper_long.tex (28 pp) = the full version with all listings (tools/extract_listings.py still
  extracts everything for it). Gong et al. 2024 citation removed from both (unrelated method).

## 2026-11-12 Hoare triple for the method (Hoare/GUTP)

- User asked for the main result stated as a Hoare triple (iterations, sidelobe levels, everything proved).
  New sessions in Hoare/ROOT, build with `tools/build_gutp.sh [-n|-b] SESSION...` (adds -d for Guarantee,
  GChecker, Pieces_G, Pieces_GOct and the Isabelle/ITrees libraries; `-n -v` lists what would be built, use it
  first so that GDCX_Final/GOCX_Final are never rebuilt by accident).
  - GPerturbative_UTP (parent Perturbative_UTP, sessions Sidelobe_Guarantee): GPerturbative_Scans (grun_frozen,
    gbusy_less, fpeak_test, fmains_below, gsel_below, gelig_test, gstopped, gstopped_grid/_arc/_top) and
    GPerturbative_UTP (programs gscan, gperturb, gperturb_ann; gperturb_ann_correct, gperturb_correct). Post:
    n <= D, w = grun .. n, m0 = main peak, grid peaks off m0+-1 <= sqmax/100 - dl, every phi above sqmax/100
    joined to m0 by an arc above sqmax/100 - 2 dl, nrm N w <= N. No oracles. ~6 min (vcg).
  - GDouble_Cross_UTP (parent GDCX_Final): gdouble_cross_correct, n <= 26, margin written as 23 / 1024.
    GOctagon_UTP (parent GOCX_Final): goctagon_correct, n <= 14, 9 / 512. Oracles: Code_Generator.holds,
    holds_by_evaluation. ~12 min each (they reload the Isabelle/ITrees theories and both vcg proofs).
  - gstopped_top: at the stop the main lobe contains every direction at least as high as the largest sample
    (backs the paper's "the main lobe rises to 0 dB"; needs 0 < dl for the all-zero-samples case).
- Traps: `c` is a leaked constant (Classify context) -> never use it as a variable; store fields (w, n, k, P, E,
  m0, ...) are constants after Perturbative_UTP, so helper lemmas go in GPerturbative_Scans (no zstore import);
  process_theories cannot import a non-ancestor session (needs a ROOT `sessions` clause) -> check with builds;
  Isabelle2026 has no `isabelle log` / eval_at: `isabelle build_log -v -T THY SESSION` shows print_state and
  writeln output; `apply (all \<open>(solves \<open>auto ...\<close>)?\<close>)` + print_state isolates the leftover VCs.
- Paper (paper.tex only; paper_long.tex not updated): Theorem 1 = triple with (a)-(d), Definition 3.1 main lobe,
  Listings 1-3 = gperturb, gdouble_cross_correct, goctagon_correct (tools/extract_listings.py: g_perturb,
  gdc_triple, goc_triple), Part C of Section 4, citations of the SEFM paper (BryantHF26) where Isabelle/ITrees is used.
- Final rebuild after reformatting the listing lines (2026-11-12, logs/gutp_final_build.log): GPerturbative_UTP
  5:55 (no oracles), GDouble_Cross_UTP 11:31 and GOctagon_UTP 11:50 (code-generator oracles only), all green.
  Paper title now "Total correctness of perturbative sidelobe nulling for phased arrays, verified in
  Isabelle/HOL"; PDF built as termination_of_perturbative_method.pdf (-jobname).
