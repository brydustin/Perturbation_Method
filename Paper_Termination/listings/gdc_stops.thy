definition gdc_stops :: "real option \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
  "gdc_stops bd t D \<longleftrightarrow> (\<forall>tm ts. tie_rule tm ts \<longrightarrow> gstops_within dcp 9 (real_of_float dc_dlf) bd tm ts t D)"
