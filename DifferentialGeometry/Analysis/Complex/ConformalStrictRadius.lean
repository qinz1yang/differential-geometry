module

public import DifferentialGeometry.Analysis.Complex.StrictRadius
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.ConformalHarmonic
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HarmonicConformalOrientation

@[expose] public section

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis

theorem norm_lt_of_contDiffOn_of_dense_conformalAt {f : ℂ → ℂ} {D Ω : Set ℂ} {x : ℂ} {r : ℝ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hdense : D ⊆ closure Ω) (hf : ContDiffOn ℝ 2 f D)
    (hconf : ∀ z ∈ Ω, ConformalAt f z) (hx : x ∈ Ω)
    (hbound : ∀ z ∈ D, ‖f z‖ ≤ r) : ∀ z ∈ D, ‖f z‖ < r :=
  norm_lt_of_analyticOnNhd_or_conj_of_conformalAt_of_norm_le hD hconn
    (analyticOnNhd_or_conj_of_harmonicOnNhd_of_eventually_conformalAt hD hconn
      (harmonicOnNhd_of_contDiffOn_of_dense_conformalAt hD hΩ hΩD hdense hf hconf) (hΩD hx)
      (Filter.mem_of_superset (hΩ.mem_nhds hx) hconf))
    (hΩD hx) (hconf x hx) hbound

end DifferentialGeometry.Analysis
