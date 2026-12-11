module

public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.TimeGradientResidual
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability
public import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
public import DifferentialGeometry.Geometry.Operator.Gradient.ChartFamilyIdentification
public import DifferentialGeometry.Analysis.Calculus.DifferentialOperator.Support
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.WeakEquation

open Geometry.Operator MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceChartResidualTransport3 : MeasurableSpace E := borel E
local instance instBorelSpaceChartResidualTransport3 : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpaceChartResidualTransport4 : MeasurableSpace M := borel M
local instance instBorelSpaceChartResidualTransport4 : BorelSpace M := ⟨rfl⟩

theorem integral_chart_time_gradient_residual_eq_of_extension
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) (u f Ψ : ℝ × M → ℝ)
    (ψ : ℝ × E → ℝ) {a b : ℝ} {W : Set E}
    (hW : IsOpen W) (hWt : W ⊆ (extChartAt I α).target)
    (hΨc : HasCompactSupport Ψ)
    (hΨs : Prod.snd '' tsupport Ψ ⊆ (chartAt H α).source)
    (hΨW : ∀ z ∈ tsupport Ψ, extChartAt I α z.2 ∈ W)
    (hext : ∀ t y, y ∈ W → Ψ (t, (extChartAt I α).symm y) = ψ (t, y))
    (hf : LocallyLipschitzOn (Ioo a b ×ˢ W)
      (fun z : ℝ × E => f (z.1, (extChartAt I α).symm z.2)))
    (hψ : LocallyLipschitzOn (Ioo a b ×ˢ W) ψ)
    (hi : Integrable (fun z : ℝ × E =>
      Integration.Measure.Chart.chartDensity (g z.1) α ((extChartAt I α).symm z.2) *
        u (z.1, (extChartAt I α).symm z.2) *
          (deriv (fun t => ψ (t, z.2)) z.1 +
            chartGradientBilin (g z.1) α ((extChartAt I α).symm z.2)
              (fderiv ℝ (fun y => f (z.1, (extChartAt I α).symm y)) z.2)
              (fderiv ℝ (fun y => ψ (z.1, y)) z.2)))
      ((volume.restrict (Ioc a b)).prod ((Integration.Measure.Chart.modelHaar (E := E)).restrict W))) :
    (∫ z, Integration.Measure.Chart.chartDensity (g z.1) α ((extChartAt I α).symm z.2) *
      u (z.1, (extChartAt I α).symm z.2) *
        (deriv (fun t => ψ (t, z.2)) z.1 +
          chartGradientBilin (g z.1) α ((extChartAt I α).symm z.2)
            (fderiv ℝ (fun y => f (z.1, (extChartAt I α).symm y)) z.2)
            (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
      ∂(volume.restrict (Ioc a b)).prod ((Integration.Measure.Chart.modelHaar (E := E)).restrict W)) =
      ∫ t in Ioc a b, ∫ x, u (t, x) * (deriv (fun s => Ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => f (t, y)) x)
          (gradientFun (g t) (fun y => Ψ (t, y)) x))
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g t) := by
  let ψc : ℝ × E → ℝ := fun z => Ψ (z.1, (extChartAt I α).symm z.2)
  have hψc : LocallyLipschitzOn (Ioo a b ×ˢ W) ψc := by
    intro z hz
    obtain ⟨C, V, hV, hC⟩ := hψ hz
    refine ⟨C, V ∩ (Ioo a b ×ˢ W), inter_mem hV self_mem_nhdsWithin, ?_⟩
    intro x hx y hy
    rw [show ψc x = ψ x from hext x.1 x.2 hx.2.2,
      show ψc y = ψ y from hext y.1 y.2 hy.2.2]
    exact hC hx.1 hy.1
  have htime (t : ℝ) (y : E) (hy : y ∈ W) :
      deriv (fun s => Ψ (s, (extChartAt I α).symm y)) t =
        deriv (fun s => ψ (s, y)) t := by
    congr 1
    funext s
    exact hext s y hy
  have hspace (t : ℝ) (y : E) (hy : y ∈ W) :
      fderiv ℝ (fun v => Ψ (t, (extChartAt I α).symm v)) y =
        fderiv ℝ (fun v => ψ (t, v)) y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hW.mem_nhds hy] with v hv
    exact hext t v hv
  have hislice := (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
  have hiwhole : ∀ᵐ t ∂volume, t ∈ Ioo a b → Integrable
      (fun y => Integration.Measure.Chart.chartDensity (g t) α ((extChartAt I α).symm y) *
        (u (t, (extChartAt I α).symm y) *
          (deriv (fun s => Ψ (s, (extChartAt I α).symm y)) t +
            chartGradientBilin (g t) α ((extChartAt I α).symm y)
              (fderiv ℝ (fun v => f (t, (extChartAt I α).symm v)) y)
              (fderiv ℝ (fun v => Ψ (t, (extChartAt I α).symm v)) y))))
      ((Integration.Measure.Chart.modelHaar (E := E)).restrict W) := by
    have haeslice := (ae_restrict_iff' measurableSet_Ioc).mp hislice
    filter_upwards [haeslice] with t ht htS
    apply (ht ⟨htS.1, htS.2.le⟩).congr
    filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
    rw [htime t y hy, hspace t y hy, mul_assoc]
  have htransport := Integration.Measure.Chart.ae_integrable_and_integral_time_gradient_residual_eq_chartDensity
    (μ := volume) g α u f Ψ isOpen_Ioo hW hWt hΨc hΨs hΨW hf hψc hiwhole
  have hmem : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae htransport, hmem] with t ht htS
  rw [(ht htS).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
  rw [htime t y hy, hspace t y hy, mul_assoc]

end DifferentialGeometry.Analysis.Parabolic.WeakEquation
