import StrideAll
import Frontier.ExactBlocks

open Real Filter Topology
open SharpT SharpT.Frontier SharpT.Frontier.Nine.AnyWindow
open SharpT.Frontier.Nine.Ordering.Support.Relax.Stride

/-- A single ordinary limit statement for the entire open probability interval. -/
theorem optimal_error_exponent {p : ℝ} (hp : 1/2 < p) (hu : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N) / N) atTop
      (𝓝 (prediction (p / (1-p)) ⌊p / (1-p)⌋₊)) := by
  rw [← exact_full hp hu]
  exact all_machine_limits hp hu

#print axioms StrideAllcover
#print axioms exact_full
#print axioms limit_full
#print axioms optimal_error_exponent
#check optimal_error_exponent
#print SharpT.Graph.Pin
#print SharpT.Graph.dist
#print SharpT.Graph.wrong
#print SharpT.Graph.errT
#print SharpT.Graph.errLim
#print SharpT.Graph.ED
#print OPT
#print SharpT.Grade.exponent
#print prediction
#print SharpT.Frontier.Nine.AnyWindow.L
#print SharpT.Frontier.Nine.AnyWindow.total
