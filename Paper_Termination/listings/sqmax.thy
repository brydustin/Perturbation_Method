definition sqmax :: "(nat \<Rightarrow> real \<times> real) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> real" where
  "sqmax p N c = Max ((sq p N c) ` {..<M})"
