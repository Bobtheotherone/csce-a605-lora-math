# NOTICE (20:52): the VM disk was full from about 20:36 to 20:51
Cause: a Mathlib download of the main session (now deleted; 9.9 GB free again). Prover jobs that ended in that window
with exit code 1 and a truncated or empty output did NOT give up: re-submit them under a new tag. Results with an
SZS/RESULT line are unaffected.
