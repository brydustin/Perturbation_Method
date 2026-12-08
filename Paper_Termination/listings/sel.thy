definition sel :: "(nat \<Rightarrow> real \<times> real) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> nat set \<Rightarrow> nat set" where
  "sel p N c E = {s \<in> E. \<forall>m \<in> E. sq p N c m \<le> sq p N c s}"
