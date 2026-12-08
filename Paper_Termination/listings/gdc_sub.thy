definition gdc_sub :: "float interval option \<Rightarrow> nat \<Rightarrow> bool" where
  "gdc_sub band j = gcheck_sector 53 dc_dlf dc_q 9 inv9_ivl band 26 (Float 1 (-26)) 100 (Float (int j) (-12)) (Float (int j + 1) (-12))"
