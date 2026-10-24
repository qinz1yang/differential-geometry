import DifferentialGeometry.Geometry.Collapse.RiemannianConeScaleApplications
import DifferentialGeometry.Geometry.Collapse.SublevelCore.JointWitnessConeRadial
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem compact_nonneg_cone_radial_witnesses {N : Type*} [mN : MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [SigmaCompactSpace N] [CompleteSpace N] [CompactSpace N]
    (g : SmoothRiemannianMetric I N)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hsec : ∀ y, SectionalBoundedBelowAt g y 0) (n : N) {δ ε e : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApprox N PUnit (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit δ) ∧
      (letI := mN.rescale R⁻¹ (inv_pos.mpr hR)
      ∃ F : N → ℝ, (∀ x, |F x - Metric.infDist x {n}| < e) ∧ F n = 0 ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x))) := by
  have hHb : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨R₀, hR₀, hall⟩ := exists_scale_eventually_cone_radial_witnesses (M := fun _ : ℕ => N)
    (fun _ => g) (fun _ => hmetric) (pointedGHConverges_const n) RadialConeData.punit
    (fun τ hτ hτ1 => exists_kleinerLottApprox_rescale_point_of_compactSpace n hτ hτ1)
    (fun i : ℕ => (i : ℝ) + 1) hHb
    (fun _ y _ => (hsec y).mono (neg_nonpos.mpr (sq_nonneg _)))
    hδ hδ1 hε hε1 he he1
  refine ⟨R₀, hR₀, fun R hR hRR => ?_⟩
  obtain ⟨_, hKL, F, -, -, hclose, -, -, -, hn, -, -, -, -, -, -, -, hsmooth, -⟩ :=
    (hall R hR hRR).exists
  exact ⟨hKL, F, hclose, hn, hsmooth⟩

end DifferentialGeometry.Geometry.Collapse
