lemma gterminal_sound:
  assumes m0: "m0 \<in> fmains (fpos q) N gcx t" and trm: "gterminal p dlf q N R Hb lo hi n0 band"
  shows "geligible (fpos q) N gdlx bd gcx t m0 = {}"
