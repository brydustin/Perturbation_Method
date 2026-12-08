theory GPerturbative_UTP
  imports GPerturbative_Scans "Perturbative_UTP.Perturbative_UTP"
begin

section \<open>The method as an ITree program\<close>

text \<open>Algorithm 1 of the paper in the ITree/UTP language, over the state \<open>pstate\<close>.  A scan computes
  the samples and their maximum, the peaks (a flat top of two equal samples counts), the main peak
  (the peak nearest the focus) and the eligible sidelobes (peaks other than the main peak and its two
  neighbours, above the threshold \<open>Pmax / 100 - dl\<close>).  The main loop corrects the loudest eligible
  sidelobe and scans again; it runs while one exists and has no iteration cap.  Ties are broken by
  arbitrary choice functions \<open>tm\<close> and \<open>ts\<close>.\<close>

program gscan "(p :: nat \<Rightarrow> real \<times> real, N :: nat, dl :: real, tm :: nat set \<Rightarrow> nat, t :: real)"
  over pstate =
"k := 0; Pmax := 0;
 while k \<noteq> M
   invariant w = old:w \<and> n = old:n \<and> k \<le> M \<and> agrees P (sq p N w) k \<and>
     Pmax = max_below 0 (sq p N w) (\<lambda>q. True) k
   variant M - k
 do P := fupd P k ((cmod (patt p N w (grid k)))\<^sup>2); Pmax := max Pmax (P k); k := k + 1 od;
 k := 0; pk := {};
 while k \<noteq> M
   invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> Pmax = old:Pmax \<and> k \<le> M \<and>
     pk = below (is_fpeak p N w) k
   variant M - k
 do if P (prev_idx k) \<le> P k \<and> P (next_idx k) \<le> P k \<and> (P (prev_idx k) < P k \<or> P (next_idx k) < P k)
    then pk := insert k pk fi; k := k + 1 od;
 k := 0; dmin := 2 * pi;
 while k \<noteq> M
   invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> Pmax = old:Pmax \<and> pk = old:pk \<and> k \<le> M \<and>
     dmin = min_below (2 * pi) (\<lambda>q. cdist (grid q) t) (\<lambda>q. q \<in> pk) k
   variant M - k
 do if k \<in> pk then dmin := min dmin (cdist (grid k) t) fi; k := k + 1 od;
 k := 0; Mn := {};
 while k \<noteq> M
   invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> Pmax = old:Pmax \<and> pk = old:pk \<and>
     dmin = old:dmin \<and> k \<le> M \<and> Mn = below (\<lambda>q. q \<in> pk \<and> cdist (grid q) t = dmin) k
   variant M - k
 do if k \<in> pk \<and> cdist (grid k) t = dmin then Mn := insert k Mn fi; k := k + 1 od;
 m0 := tm Mn;
 k := 0; E := {};
 while k \<noteq> M
   invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> Pmax = old:Pmax \<and> pk = old:pk \<and>
     m0 = old:m0 \<and> k \<le> M \<and> E = below (\<lambda>q. q \<in> gelig p N dl None tm w t) k
   variant M - k
 do if k \<in> pk \<and> k \<noteq> m0 \<and> k \<noteq> prev_idx m0 \<and> k \<noteq> next_idx m0 \<and> P k > Pmax / 100 - dl
    then E := insert k E fi;
   k := k + 1 od"

text \<open>The method.  \<open>gperturb_ann\<close> is \<open>gperturb\<close> with the main loop annotated; \<open>D\<close> occurs only in
  the annotation.\<close>

program gperturb "(p :: nat \<Rightarrow> real \<times> real, N :: nat, dl :: real, tm :: nat set \<Rightarrow> nat,
    ts :: nat set \<Rightarrow> nat, t :: real)" over pstate =
"w := (\<lambda>j. cnj (steer p t j)); n := 0;
 gscan (p, N, dl, tm, t);
 while E \<noteq> {}
 do
   k := 0; best := 0;
   while k \<noteq> M
     invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> E = old:E \<and> m0 = old:m0 \<and> k \<le> M \<and>
       best = max_below 0 (sq p N w) (\<lambda>q. q \<in> E) k
     variant M - k
   do if k \<in> E then best := max best (P k) fi; k := k + 1 od;
   k := 0; Ls := {};
   while k \<noteq> M
     invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> E = old:E \<and> m0 = old:m0 \<and>
       best = old:best \<and> k \<le> M \<and> Ls = below (\<lambda>q. q \<in> E \<and> sq p N w q = best) k
     variant M - k
   do if k \<in> E \<and> P k = best then Ls := insert k Ls fi; k := k + 1 od;
   ms := ts Ls;
   w := (\<lambda>j. w j - patt p N w (grid ms) / of_nat N * cnj (steer p (grid ms) j));
   n := n + 1;
   gscan (p, N, dl, tm, t)
 od"

program gperturb_ann "(p :: nat \<Rightarrow> real \<times> real, N :: nat, dl :: real, tm :: nat set \<Rightarrow> nat,
    ts :: nat set \<Rightarrow> nat, t :: real, D :: nat)" over pstate =
"w := (\<lambda>j. cnj (steer p t j)); n := 0;
 gscan (p, N, dl, tm, t);
 while E \<noteq> {}
   invariant w = grun p N dl None tm ts t n \<and> n \<le> D \<and> (\<forall>q<M. P q = sq p N w q) \<and>
     m0 = tm (fmains p N w t) \<and> E = gelig p N dl None tm w t
   variant D - n
 do
   k := 0; best := 0;
   while k \<noteq> M
     invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> E = old:E \<and> m0 = old:m0 \<and> k \<le> M \<and>
       best = max_below 0 (sq p N w) (\<lambda>q. q \<in> E) k
     variant M - k
   do if k \<in> E then best := max best (P k) fi; k := k + 1 od;
   k := 0; Ls := {};
   while k \<noteq> M
     invariant w = old:w \<and> n = old:n \<and> P = old:P \<and> E = old:E \<and> m0 = old:m0 \<and>
       best = old:best \<and> k \<le> M \<and> Ls = below (\<lambda>q. q \<in> E \<and> sq p N w q = best) k
     variant M - k
   do if k \<in> E \<and> P k = best then Ls := insert k Ls fi; k := k + 1 od;
   ms := ts Ls;
   w := (\<lambda>j. w j - patt p N w (grid ms) / of_nat N * cnj (steer p (grid ms) j));
   n := n + 1;
   gscan (p, N, dl, tm, t)
 od"

lemma gperturb_ann_is_gperturb:
  "gperturb_ann (p, N, dl, tm, ts, t, D) = gperturb (p, N, dl, tm, ts, t)"
  by (simp add: gperturb_ann_def gperturb_def while_inv_var_def)

subsection \<open>Total correctness\<close>

theorem gperturb_ann_correct:
  assumes stop: "gstops_within p N dl None tm ts t D" and tr: "tie_rule tm ts"
    and G: "\<And>j. j < N \<Longrightarrow> gam p j \<le> G" and dl: "2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8 \<le> dl"
  shows "H[True] gperturb_ann (p, N, dl, tm, ts, t, D)
    [n \<le> D \<and> w = grun p N dl None tm ts t n \<and> m0 = tm (fmains p N w t) \<and>
     (\<forall>m<M. is_fpeak p N w m \<and> m \<noteq> m0 \<and> m \<noteq> prev_idx m0 \<and> m \<noteq> next_idx m0 \<longrightarrow>
        sq p N w m \<le> sqmax p N w / 100 - dl) \<and>
     (\<forall>\<phi>. pw p N w \<phi> > sqmax p N w / 100 \<longrightarrow>
        (\<exists>y. lift m0 y \<and> (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
           pw p N w \<theta> > sqmax p N w / 100 - 2 * dl))) \<and>
     nrm N w \<le> N]"
  unfolding gperturb_ann_def gscan_def
  apply (simp only: prod.case kcomp_assoc)
  apply vcg
  apply (simp_all only: fun_eq_iff [symmetric] c0_lam corr_lam sq_patt)
  apply (simp_all add: gscan_simps agrees_fupd fupd_at gbusy_less [OF stop])
  apply (all \<open>(solves \<open>auto simp: c0_def corr_def dest: gbusy_mem [OF stop]\<close>)?\<close>)
  apply (all \<open>(solves \<open>auto simp: below_def is_fpeak_def gelig_def geligible_def in_band_def less_Suc_eq\<close>)?\<close>)
  subgoal by (rule gstopped_grid; assumption)
  subgoal by (rule gstopped_arc [OF tr G dl]; assumption)
  subgoal by (rule nrm_grun)
  done

text \<open>The same for the program without annotations.\<close>

corollary gperturb_correct:
  assumes "gstops_within p N dl None tm ts t D" "tie_rule tm ts"
    "\<And>j. j < N \<Longrightarrow> gam p j \<le> G" "2 * (real N)\<^sup>2 * (G + 2 * G\<^sup>2) * hM\<^sup>2 / 8 \<le> dl"
  shows "H[True] gperturb (p, N, dl, tm, ts, t)
    [n \<le> D \<and> w = grun p N dl None tm ts t n \<and> m0 = tm (fmains p N w t) \<and>
     (\<forall>m<M. is_fpeak p N w m \<and> m \<noteq> m0 \<and> m \<noteq> prev_idx m0 \<and> m \<noteq> next_idx m0 \<longrightarrow>
        sq p N w m \<le> sqmax p N w / 100 - dl) \<and>
     (\<forall>\<phi>. pw p N w \<phi> > sqmax p N w / 100 \<longrightarrow>
        (\<exists>y. lift m0 y \<and> (\<forall>\<theta>. min \<phi> y \<le> \<theta> \<and> \<theta> \<le> max \<phi> y \<longrightarrow>
           pw p N w \<theta> > sqmax p N w / 100 - 2 * dl))) \<and>
     nrm N w \<le> N]"
  using gperturb_ann_correct [OF assms] by (simp only: gperturb_ann_is_gperturb)

ML \<open>writeln ("oracles: " ^ commas (map (#1 o #1) (Thm_Deps.all_oracles
  [@{thm gperturb_correct}, @{thm gstopped_top}])))\<close>

end
