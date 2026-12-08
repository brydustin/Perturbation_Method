lemma gsel_cand:
  assumes m0: "m0 \<in> fmains (fpos q) N gcx t" and s: "s \<in> sel (fpos q) N gcx (geligible (fpos q) N gdlx bd gcx t m0)"
  shows "gcand p dlf q N R Hb lo hi n0 band s"
