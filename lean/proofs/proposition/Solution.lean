-- trureturing-ref: 6f26302efe1eebff1dffa3247566146fd76a0698
import Target
import D5.S3.Combinatorics.Graph.CopsAndRobbers.KowalReversiblePatrol

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ KowalReversiblePatrol.claim
  exact KowalReversiblePatrol.result
