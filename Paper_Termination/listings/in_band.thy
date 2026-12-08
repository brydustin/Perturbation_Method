definition in_band :: "real option \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
  "in_band band t m \<longleftrightarrow> (case band of None \<Rightarrow> True | Some \<Delta> \<Rightarrow> cdist (grid m) t > \<Delta>)"
