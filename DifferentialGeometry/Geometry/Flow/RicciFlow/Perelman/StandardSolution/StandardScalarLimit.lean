module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarBlowup

@[expose] public section

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLimit.E3 := EuclideanSpace ℝ (Fin 3)

theorem standard_scalar_limit_tendsto_atTop_of_endpoint_blowup
    (S : ℕ → PartialStandardSolution) (time : ℕ → ℝ)
    {tau : ℝ} (htau : 0 < tau)
    (htime : ∀ᶠ i in atTop, time i ∈ (S i).domain ∧ tau ≤ time i ∧ time i < 1)
    (rho : ℝ) (ell : ℕ → ℝ) (hell : Tendsto ell atTop (𝓝 rho))
    (γ : ℕ → ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLimit.E3)
    (hendpoint : Tendsto (fun i => metricScalarAt ((S i).metric (time i)) (γ i (ell i)))
      atTop atTop)
    (hdist : ∀ s : Ico 0 rho, ∀ᶠ i in atTop,
      riemannianEDistOf ((S i).metric (time i)) (γ i s) (γ i (ell i)) ≤
        ENNReal.ofReal (ell i - s))
    (R : Ico 0 rho → ℝ)
    (hscalar : ∀ s : Ico 0 rho,
      Tendsto (fun i => metricScalarAt ((S i).metric (time i)) (γ i s)) atTop (𝓝 (R s))) :
    Tendsto R (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨r, C, hr, _, hbound⟩ :=
    exists_standard_scalar_bound_on_ball_of_scalar_le htau (B + 1)
  have hgap : Tendsto (fun s : Ico 0 rho => rho - (s : ℝ))
      (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub
      (tendsto_comap : Tendsto (Subtype.val : Ico 0 rho → ℝ) _ (𝓝 rho))
  filter_upwards [hgap.eventually (Iio_mem_nhds hr)] with s hs
  by_contra hnot
  have hlow : R s < B + 1 := (lt_of_not_ge hnot).trans (lt_add_one B)
  have hcenter := (hscalar s).eventually_lt_const hlow
  have hremain := (hell.sub_const (s : ℝ)).eventually_lt_const hs
  have hhigh := hendpoint.eventually_gt_atTop C
  obtain ⟨i, hti, hdi, hci, hri, hhi⟩ :=
    (htime.and ((hdist s).and (hcenter.and (hremain.and hhigh)))).exists
  have hball : γ i (ell i) ∈ riemannianClosedBallOf ((S i).metric (time i)) (γ i s) r :=
    hdi.trans (ENNReal.ofReal_le_ofReal hri.le)
  exact hhi.not_ge (hbound (S i) (time i) hti.1 hti.2.1 hti.2.2 (γ i s) hci.le
    (γ i (ell i)) hball)

end DifferentialGeometry.RicciFlow
