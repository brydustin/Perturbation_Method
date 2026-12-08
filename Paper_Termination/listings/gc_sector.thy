definition gcheck_sector :: "nat \<Rightarrow> float \<Rightarrow> (nat \<Rightarrow> float \<times> float) \<Rightarrow> nat \<Rightarrow> float interval \<Rightarrow> float interval option \<Rightarrow> nat \<Rightarrow> float \<Rightarrow> nat \<Rightarrow> float \<Rightarrow> float \<Rightarrow> bool" where
  "gcheck_sector p dlf q N IN band Dmax wmin f lo hi =
     (let kl = kernelL p q N; gl = gridLst p in
      gverify_impl p dlf q N IN kl gl band Dmax wmin f lo hi [] kl (hbL p q N kl))"
