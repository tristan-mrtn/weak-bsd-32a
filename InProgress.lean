import WeakBSD32a

/-!
# Theorems in progress

`scripts/check_axioms.sh` prints their axioms and reports them as "in progress" (they may depend
on `sorryAx`) without failing. Move a theorem to `Verify.lean` once it is finished.
-/

open WeakBSD32a

#print axioms InfiniteFamily.infinite_setOf_weakBSDRankZero
#print axioms TwistCentralValue.centralValue_ne_zero
