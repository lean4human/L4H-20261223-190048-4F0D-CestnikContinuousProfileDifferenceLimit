import Mathlib.Analysis.Real.Sqrt

noncomputable def cestnikProfile (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt 2) * Real.sqrt x

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun x : ℝ => cestnikProfile (x + 1) -
      cestnikProfile (x - (cestnikProfile (cestnikProfile x)) ^ 2))
    Filter.atTop (nhds (1 : ℝ))
