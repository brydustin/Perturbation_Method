theory GOctagon_UTP
  imports "GPerturbative_UTP.GPerturbative_UTP" "GOCX_Final.GOctagon_Final"
begin

text \<open>The octagon, margin \<open>9/512\<close>: for every focus angle and every tie rule the program stops
  after at most 14 corrections, and then the sidelobes are at or below the levels below.\<close>

theorem goctagon_correct:
  assumes "tie_rule tm ts"
  shows "H[True] gperturb (ocp, 9, 9 / 512, tm, ts, t)
    [n \<le> 14 \<and> w = grun ocp 9 (9 / 512) None tm ts t n \<and> m0 = tm (fmains ocp 9 w t) \<and>
     (\<forall>m<M. is_fpeak ocp 9 w m \<and> m \<noteq> m0 \<and> m \<noteq> prev_idx m0 \<and> m \<noteq> next_idx m0 \<longrightarrow>
        sq ocp 9 w m \<le> sqmax ocp 9 w / 100 - 9 / 512) \<and>
     (\<forall>\<phi>. pw ocp 9 w \<phi> > sqmax ocp 9 w / 100 \<longrightarrow>
        (\<exists>y. lift m0 y \<and> (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
           pw ocp 9 w \<theta> > sqmax ocp 9 w / 100 - 2 * (9 / 512)))) \<and>
     nrm 9 w \<le> 9]"
  using gperturb_correct [OF goctagon_stops_no_band [OF assms] assms oc_gam oc_dl_ok]
  by (simp only: oc_dlf_val of_nat_numeral)

ML \<open>writeln ("oracles: " ^ commas (map (#1 o #1) (Thm_Deps.all_oracles [@{thm goctagon_correct}])))\<close>

end
