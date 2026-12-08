theorem gdc_stops_all:
  assumes base: "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> pi/4 \<Longrightarrow> gdc_stops bd t D"
  shows "gdc_stops bd t D"
