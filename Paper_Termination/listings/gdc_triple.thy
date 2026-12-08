theorem gdouble_cross_correct:
  assumes "tie_rule tm ts"
  shows "H[True] gperturb (dcp, 9, 23 / 1024, tm, ts, t)
    [n \<le> 26 \<and> w = grun dcp 9 (23 / 1024) None tm ts t n \<and> m0 = tm (fmains dcp 9 w t) \<and>
     (\<forall>m<M. is_fpeak dcp 9 w m \<and> m \<noteq> m0 \<and> m \<noteq> prev_idx m0 \<and> m \<noteq> next_idx m0 \<longrightarrow>
        sq dcp 9 w m \<le> sqmax dcp 9 w / 100 - 23 / 1024) \<and>
     (\<forall>\<phi>. pw dcp 9 w \<phi> > sqmax dcp 9 w / 100 \<longrightarrow>
        (\<exists>y. lift m0 y \<and> (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
           pw dcp 9 w \<theta> > sqmax dcp 9 w / 100 - 2 * (23 / 1024)))) \<and>
     nrm 9 w \<le> 9]"
  using gperturb_correct [OF gdouble_cross_stops_no_band [OF assms] assms dc_gam dc_dl_ok]
  by (simp only: dc_dlf_val of_nat_numeral)
