theory GPerturbative_Scans
  imports "Perturbative_UTP.Perturbative_Scans" "Sidelobe_Guarantee.G_Guarantee"
begin

section \<open>Facts about the scans of the method\<close>

text \<open>Used by the ITree/UTP proof in GPerturbative_UTP.\<close>

subsection \<open>The run\<close>

lemma grun_frozen:
  assumes "gelig p N dl None tm (grun p N dl None tm ts t n) t = {}"
  shows "grun p N dl None tm ts t (n + k) = grun p N dl None tm ts t n"
  using assms by (induction k) simp_all

text \<open>A run that has not stopped at step \<open>n\<close> stops later, so \<open>n\<close> is below the bound.\<close>
lemma gbusy_less:
  assumes "gstops_within p N dl None tm ts t D"
    and "gelig p N dl None tm (grun p N dl None tm ts t n) t \<noteq> {}"
  shows "n < D"
proof -
  obtain n0 where n0: "n0 \<le> D" "gelig p N dl None tm (grun p N dl None tm ts t n0) t = {}"
    using assms(1) unfolding gstops_within_def by blast
  have "n < n0"
  proof (rule ccontr)
    assume "\<not> n < n0"
    then have "grun p N dl None tm ts t n = grun p N dl None tm ts t n0"
      using grun_frozen [OF n0(2), where k = "n - n0"] by simp
    with n0(2) assms(2) show False by simp
  qed
  with n0(1) show ?thesis by simp
qed

lemma gbusy_mem:
  assumes "gstops_within p N dl None tm ts t D" "x \<in> gelig p N dl None tm (grun p N dl None tm ts t n) t"
  shows "n < D"
  using assms by (intro gbusy_less) auto

subsection \<open>What the scans compute\<close>

lemma fpeak_test:
  "(sq p N w (prev_idx k) \<le> sq p N w k \<and> sq p N w (next_idx k) \<le> sq p N w k \<and>
    (sq p N w (prev_idx k) < sq p N w k \<or> sq p N w (next_idx k) < sq p N w k)) = is_fpeak p N w k"
  by (simp add: is_fpeak_def)

lemma below_fpeaks: "below (is_fpeak p N w) M = fpeaks p N w"
  unfolding below_def fpeaks_def ..

text \<open>The peaks nearest the focus: \<open>2\<pi>\<close> exceeds every circular distance.\<close>
lemma fmains_below:
  "below (\<lambda>q. q \<in> fpeaks p N w \<and>
      cdist (grid q) t = min_below (2 * pi) (\<lambda>q. cdist (grid q) t) (\<lambda>q. q \<in> fpeaks p N w) M) M
    = fmains p N w t"
    (is "below (\<lambda>q. _ \<and> _ = ?d) M = _")
proof -
  have K: "below (\<lambda>q. q \<in> fpeaks p N w) M = fpeaks p N w"
    unfolding below_def fpeaks_def by auto
  have d: "?d = Min (insert (2 * pi) ((\<lambda>q. cdist (grid q) t) ` fpeaks p N w))"
    unfolding min_below_def K ..
  have le: "?d \<le> cdist (grid q) t" if "q \<in> fpeaks p N w" for q
    unfolding d using finite_fpeaks that by (intro Min_le) auto
  have "?d \<in> insert (2 * pi) ((\<lambda>q. cdist (grid q) t) ` fpeaks p N w)"
    unfolding d using finite_fpeaks by (intro Min_in) auto
  then have at: "?d = 2 * pi \<or> (\<exists>q \<in> fpeaks p N w. ?d = cdist (grid q) t)" by auto
  show ?thesis
  proof (intro set_eqI iffI)
    fix m assume "m \<in> below (\<lambda>q. q \<in> fpeaks p N w \<and> cdist (grid q) t = ?d) M"
    then have m: "m \<in> fpeaks p N w" "cdist (grid m) t = ?d" unfolding below_def by auto
    then show "m \<in> fmains p N w t" using le unfolding fmains_def by auto
  next
    fix m assume "m \<in> fmains p N w t"
    then have mp: "m \<in> fpeaks p N w" and min: "\<forall>q\<in>fpeaks p N w. cdist (grid m) t \<le> cdist (grid q) t"
      unfolding fmains_def by auto
    have "?d \<le> cdist (grid m) t" using le mp by blast
    moreover have "cdist (grid m) t \<le> ?d"
    proof (cases "?d = 2 * pi")
      case True
      then show ?thesis using cdist_le_pi [of "grid m" t] pi_gt_zero by linarith
    next
      case False
      then obtain q where "q \<in> fpeaks p N w" "?d = cdist (grid q) t" using at by blast
      then show ?thesis using min by auto
    qed
    ultimately have "cdist (grid m) t = ?d" by linarith
    moreover have "m < M" using mp unfolding fpeaks_def by simp
    ultimately show "m \<in> below (\<lambda>q. q \<in> fpeaks p N w \<and> cdist (grid q) t = ?d) M"
      using mp unfolding below_def by simp
  qed
qed

text \<open>The loudest peaks of a set of peaks.\<close>
lemma gsel_below:
  assumes E: "E \<subseteq> fpeaks p N w"
  shows "below (\<lambda>q. q \<in> E \<and> sq p N w q = max_below 0 (sq p N w) (\<lambda>q. q \<in> E) M) M = sel p N w E"
    (is "below (\<lambda>q. _ \<and> _ = ?b) M = _")
proof -
  have EM: "q < M" if "q \<in> E" for q using that E unfolding fpeaks_def by auto
  have K: "below (\<lambda>q. q \<in> E) M = E" using EM unfolding below_def by auto
  have b: "?b = Max (insert 0 (sq p N w ` E))" unfolding max_below_def K ..
  have fin: "finite E" using E finite_fpeaks by (rule finite_subset)
  have le: "sq p N w q \<le> ?b" if "q \<in> E" for q unfolding b using fin that by (intro Max_ge) auto
  have "?b \<in> insert 0 (sq p N w ` E)" unfolding b using fin by (intro Max_in) auto
  then have at: "?b = 0 \<or> (\<exists>q \<in> E. ?b = sq p N w q)" by auto
  show ?thesis
  proof (intro set_eqI iffI)
    fix q assume "q \<in> below (\<lambda>q. q \<in> E \<and> sq p N w q = ?b) M"
    then have q: "q \<in> E" "sq p N w q = ?b" unfolding below_def by auto
    then show "q \<in> sel p N w E" using le unfolding sel_def by auto
  next
    fix q assume "q \<in> sel p N w E"
    then have q: "q \<in> E" and top: "\<forall>m\<in>E. sq p N w m \<le> sq p N w q" unfolding sel_def by auto
    have "sq p N w q \<le> ?b" using le q by blast
    moreover have "?b \<le> sq p N w q"
    proof (cases "?b = 0")
      case True
      then show ?thesis using sq_nonneg [of p N w q] by simp
    next
      case False
      then obtain r where "r \<in> E" "?b = sq p N w r" using at by blast
      then show ?thesis using top by auto
    qed
    ultimately have "sq p N w q = ?b" by linarith
    then show "q \<in> below (\<lambda>q. q \<in> E \<and> sq p N w q = ?b) M"
      using q EM [OF q] unfolding below_def by simp
  qed
qed

lemma gelig_subset_fpeaks: "gelig p N dl band tm w t \<subseteq> fpeaks p N w"
  by (auto simp: gelig_def geligible_def)

text \<open>The test of the scan, in the form the simplifier leaves it.\<close>
lemma gelig_test:
  "(k \<in> fpeaks p N w \<and> k \<noteq> tm (fmains p N w t) \<and> k \<noteq> prev_idx (tm (fmains p N w t)) \<and>
     k \<noteq> next_idx (tm (fmains p N w t)) \<and> sqmax p N w / 100 - dl < sq p N w k)
   = (k \<in> gelig p N dl None tm w t)"
  by (auto simp: gelig_def geligible_def in_band_def)

lemma below_gelig: "below (\<lambda>q. q \<in> gelig p N dl None tm w t) M = gelig p N dl None tm w t"
  using gelig_subset_fpeaks [of p N dl None tm w t] unfolding below_def fpeaks_def by auto

lemmas gscan_simps = below_0 below_Suc max_below_0 max_below_Suc min_below_0 min_below_Suc
  agrees_0 agrees_Suc agrees_M max_below_sqmax fpeak_test below_fpeaks fmains_below gsel_below
  gelig_test below_gelig gelig_subset_fpeaks prev_lt next_lt less_M Suc_le_eq variant_step

subsection \<open>The state at the stop\<close>

text \<open>What holds when nothing is eligible: every peak other than the main peak and its two
  neighbours is at or below the threshold, every direction where the true pattern is above
  \<open>-20\<close> dB is joined to the main peak by an arc above \<open>-20\<close> dB less \<open>2 dl\<close>, and the weights
  have squared norm at most \<open>N\<close>.\<close>

lemma gstopped:
  assumes tr: "tie_rule tm ts" and G: "\<And>j. j < N \<Longrightarrow> gam p j \<le> G"
    and dl: "2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8 \<le> dl"
    and stop: "gelig p N dl None tm (grun p N dl None tm ts t n) t = {}"
  defines "v \<equiv> grun p N dl None tm ts t n"
  shows "(\<forall>m<M. is_fpeak p N v m \<and> m \<noteq> tm (fmains p N v t) \<and> m \<noteq> prev_idx (tm (fmains p N v t)) \<and>
            m \<noteq> next_idx (tm (fmains p N v t)) \<longrightarrow> sq p N v m \<le> sqmax p N v / 100 - dl) \<and>
         (\<forall>\<phi>. pw p N v \<phi> > sqmax p N v / 100 \<longrightarrow>
            (\<exists>y. lift (tm (fmains p N v t)) y \<and>
               (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow> pw p N v \<theta> > sqmax p N v / 100 - 2 * dl))) \<and>
         nrm N v \<le> real N"
proof (intro conjI allI impI)
  fix m assume mM: "m < M" and m: "is_fpeak p N v m \<and> m \<noteq> tm (fmains p N v t) \<and>
    m \<noteq> prev_idx (tm (fmains p N v t)) \<and> m \<noteq> next_idx (tm (fmains p N v t))"
  then have "m \<in> fpeaks p N v" by (simp add: fpeaks_def)
  then show "sq p N v m \<le> sqmax p N v / 100 - dl"
    using stop m unfolding v_def by (auto simp: gelig_def geligible_def in_band_def not_less)
next
  fix \<phi> assume phi: "pw p N v \<phi> > sqmax p N v / 100"
  have "Hc v p N \<le> 2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2)"
    unfolding v_def by (rule Hc_le_norm [OF G nrm_grun])
  then have "Hc v p N * hM\<^sup>2 / 8 \<le> 2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8"
    by (intro divide_right_mono mult_right_mono) auto
  with dl have h: "Hc v p N * hM\<^sup>2 / 8 \<le> dl" by linarith
  show "\<exists>y. lift (tm (fmains p N v t)) y \<and>
          (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow> pw p N v \<theta> > sqmax p N v / 100 - 2 * dl)"
    by (rule guarantee_no_band [OF stop [folded v_def] tr h phi])
next
  show "nrm N v \<le> real N" unfolding v_def by (rule nrm_grun)
qed

text \<open>The three facts at the stop, in the form the verification conditions take.\<close>

lemma gstopped_grid:
  assumes "{} = gelig p N dl None tm v t" "m < M" "is_fpeak p N v m" "m \<noteq> tm (fmains p N v t)"
    "m \<noteq> prev_idx (tm (fmains p N v t))" "m \<noteq> next_idx (tm (fmains p N v t))"
  shows "sq p N v m \<le> sqmax p N v / 100 - dl"
proof -
  have "m \<in> fpeaks p N v" using assms(2,3) by (simp add: fpeaks_def)
  moreover have "m \<notin> gelig p N dl None tm v t" using assms(1) by simp
  ultimately show ?thesis using assms(4-6) by (auto simp: gelig_def geligible_def in_band_def)
qed

lemma gstopped_arc:
  assumes tr: "tie_rule tm ts" and G: "\<And>j. j < N \<Longrightarrow> gam p j \<le> G"
    and dl: "2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8 \<le> dl"
    and stop: "{} = gelig p N dl None tm (grun p N dl None tm ts t n) t"
    and phi: "sqmax p N (grun p N dl None tm ts t n) < pw p N (grun p N dl None tm ts t n) \<phi> * 100"
  shows "\<exists>y. lift (tm (fmains p N (grun p N dl None tm ts t n) t)) y \<and>
           (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
              sqmax p N (grun p N dl None tm ts t n) / 100 - 2 * dl < pw p N (grun p N dl None tm ts t n) \<theta>)"
proof -
  have "pw p N (grun p N dl None tm ts t n) \<phi> > sqmax p N (grun p N dl None tm ts t n) / 100"
    using phi by linarith
  then show ?thesis using gstopped [OF tr G dl stop [symmetric]] by blast
qed

text \<open>The main lobe contains every direction where the true pattern is at least the largest sample,
  in particular the largest sample itself (0 dB) and the maximum of the true pattern.  (If the
  largest sample is 0, every arc is above \<open>-2 dl\<close>.)\<close>

lemma gstopped_top:
  assumes tr: "tie_rule tm ts" and G: "\<And>j. j < N \<Longrightarrow> gam p j \<le> G"
    and dl: "2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8 \<le> dl" and dl0: "0 < dl"
    and stop: "gelig p N dl None tm (grun p N dl None tm ts t n) t = {}"
    and top: "sqmax p N (grun p N dl None tm ts t n) \<le> pw p N (grun p N dl None tm ts t n) \<phi>"
  shows "\<exists>y. lift (tm (fmains p N (grun p N dl None tm ts t n) t)) y \<and>
           (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
              sqmax p N (grun p N dl None tm ts t n) / 100 - 2 * dl < pw p N (grun p N dl None tm ts t n) \<theta>)"
proof (cases "0 < sqmax p N (grun p N dl None tm ts t n)")
  case True
  then have "pw p N (grun p N dl None tm ts t n) \<phi> > sqmax p N (grun p N dl None tm ts t n) / 100"
    using top by linarith
  then show ?thesis using gstopped [OF tr G dl stop] by blast
next
  case False
  have "sqmax p N (grun p N dl None tm ts t n) / 100 - 2 * dl < pw p N (grun p N dl None tm ts t n) \<theta>" for \<theta>
  proof -
    have "0 \<le> pw p N (grun p N dl None tm ts t n) \<theta>" by (simp add: pw_def)
    then show ?thesis using False dl0 by linarith
  qed
  then show ?thesis using lift_grid by blast
qed

end
