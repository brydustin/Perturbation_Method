definition prev_idx :: "nat \<Rightarrow> nat" where "prev_idx m = (m + M - 1) mod M"
definition next_idx :: "nat \<Rightarrow> nat" where "next_idx m = (m + 1) mod M"
