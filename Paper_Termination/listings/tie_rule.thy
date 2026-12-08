definition tie_rule :: "(nat set \<Rightarrow> nat) \<Rightarrow> (nat set \<Rightarrow> nat) \<Rightarrow> bool" where
  "tie_rule tm ts \<longleftrightarrow> (\<forall>S. S \<noteq> {} \<and> finite S \<longrightarrow> tm S \<in> S) \<and> (\<forall>S. S \<noteq> {} \<and> finite S \<longrightarrow> ts S \<in> S)"
