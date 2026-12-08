#!/bin/bash
# refresh27.sh: collect g27 summaries from both VMs, store sound single-problem proofs, recompute the g27 ledger
SP=/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663
E=/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext
SSHO="-i $HOME/.ssh/lean_gce_ed25519 -o BatchMode=yes -o ConnectTimeout=20 -o ControlMaster=auto -o ControlPath=$HOME/.ssh/cm-%r@%h-%p -o ControlPersist=3600"   # ONE shared connection per VM (lesson of 08:49)
H=$(cat /home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/lean_remote/host.txt); H2=team@<vm2-ip>
for r in g27y g27m g27t g27z g27p g27L g27mt g27e g27n g27r g27s; do
  : > $SP/ax_${r}_all.txt
  for h in $H $H2; do timeout 300 ssh $SSHO $h "cd ~/night; [ -d $r ] && ./usedax.sh $r" >> $SP/ax_${r}_all.txt 2>/dev/null; done
done
for r in g27px g27rz; do
  a=$SP/ax_${r}p_all.txt; : > $a
  for h in $H $H2; do timeout 300 ssh $SSHO $h "cd ~/night; [ -d $r ] && ./usedaxp.sh $r" >> $a 2>/dev/null; done
done
for r in g27x2 g27x2c g27cs g27zc g27cx g27zs/core g27kc g27kc2 g27kcs g27mc g27mq g27mf g27tf; do
  a=$SP/ax_$(echo $r | cut -d/ -f1)_all.txt; : > $a
  for h in $H $H2; do timeout 300 ssh $SSHO $h "cd ~/night; [ -d $r ] && ./usedax.sh $r" >> $a 2>/dev/null; done
done
BAD='^(l1_lx_up|i_hist_lx_up|l1_lx_rt|i_hist_lx_rt|l1_lx_rtwa|i_hist_lx_rtwa|l1_lm_W1|i_hist_lm_W1|l1_lm_samexb|l1_lm_W1dA|l2_sr_rt|l2_sr_wcode|l2_sr_p2|l2_sr_p2u|l2_sr_rtv|l2_sr_wcodev|i_ct_l2|i_ct_l2v|i_st_PP.*)$'
for spec in "$H:g27q" "$H:g27j" "$H2:g27b2" "$H2:g27i" "$H2:g27cc" "$H2:g27cb" "$H:g27w" "$H:g27nc" "$H2:g27h2" "$H:g27rc" "$H2:g27sc"; do
  h=${spec%%:*}; r=${spec##*:}; mkdir -p $SP/out_$r
  timeout 60 scp -q $SSHO "$h:night/$r/*.out" $SP/out_$r/ 2>/dev/null
  for f in $SP/out_$r/*.out; do
    [ -f "$f" ] || continue; n=$(basename $f .out); grep -q "SZS status Theorem" $f || continue
    [ -f $E/proofs/${r}_$n.out ] && continue
    u=$(grep -o "file('[^']*','[a-zA-Z0-9_]*')" $f | sed "s/.*','//; s/')//" | sort -u)
    if echo "$u" | grep -qE "$BAD"; then echo "NOT STORED (excluded axiom) $r/$n"; continue; fi
    (echo "STATUS Theorem (round $r: general route on the ct_l2g base (g27); see gen_ext27*.py, NOTEBOOK)"; cat $f) > $E/proofs/${r}_$n.out
    echo "stored $r/$n: $(echo "$u" | grep -E '^(l1_|l2_|i_|case_|lem_)' | tr '\n' ' ')"
  done
done
cd $E
cat g24g/index.txt g24x/index.txt g24y/index.txt g27m/index.txt g27z/index.txt | sort -u > $SP/index_all27.txt
SRCS="proofs $SP/out20/g20 $SP/out21/g20 $SP/out20/g21 $SP/out23 $SP/out23d $SP/out23e $SP/ax_g23b.txt $SP/ax_g23d.txt $SP/ax_g23ef.txt $SP/ax_g24b_A.txt $SP/ax_g24g.txt $SP/ax_g24x.txt $SP/ax_g24y.txt $SP/ax_g26g.txt $SP/ax_g26g_fyfb.txt $SP/ax_g27y_all.txt $SP/ax_g27m_all.txt $SP/ax_g27t_all.txt $SP/ax_g27z_all.txt $SP/ax_g27p_all.txt $SP/ax_g27L_all.txt $SP/ax_g27mt_all.txt $SP/ax_g27e_all.txt $SP/ax_g27n_all.txt $SP/ax_g27r_all.txt $SP/ax_g27x2_all.txt $SP/ax_g27x2c_all.txt $SP/ax_g27cs_all.txt $SP/ax_g27zc_all.txt $SP/ax_g27cx_all.txt $SP/ax_g27zs_all.txt $SP/ax_g27pxp_all.txt $SP/ax_g27rzp_all.txt $SP/ax_g27kc_all.txt $SP/ax_g27kc2_all.txt $SP/ax_g27kcs_all.txt $SP/ax_g27mc_all.txt $SP/ax_g27mq_all.txt $SP/ax_g27mf_all.txt $SP/ax_g27tf_all.txt"
NO_CTS=1 MEMBERSOUT=$SP/members_nocts.txt python3 $SP/gledger27.py $SP/index_all27.txt $SRCS > /dev/null 2>&1   # pass 1: closure without i_cts proofs
CTS_ALLOWED=$SP/members_nocts.txt OPENOUT=$SP/open_now27.txt python3 $SP/gledger27.py $SP/index_all27.txt $SRCS > $SP/gledger27_now.txt 2>&1
head -1 $SP/gledger27_now.txt
grep "OPEN" $SP/gledger27_now.txt | awk '{print $1, $2, $3}' | tr '\n' ';'; echo
echo "open sub-cases in the closure: $(wc -l < $SP/open_now27.txt)"
