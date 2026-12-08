theorem gverify_sound:
  assumes IN: "1 / real N \<in>\<^sub>r IN" and bd: "band_in bd band" and tr: "tie_rule tm ts"
  shows "gverify p dlf q N IN n0f band Dmax wmin f lo hi \<sigma> \<Longrightarrow> length \<sigma> \<le> Dmax \<Longrightarrow>
         real_of_float lo \<le> t \<Longrightarrow> t \<le> real_of_float hi \<Longrightarrow>
         gcorrs (fpos q) N (real_of_float dlf) bd tm ts t (length \<sigma>) = \<sigma> \<Longrightarrow>
         gstops_within (fpos q) N (real_of_float dlf) bd tm ts t Dmax"
