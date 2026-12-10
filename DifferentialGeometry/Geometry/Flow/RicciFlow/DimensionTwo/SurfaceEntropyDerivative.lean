module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeVariation
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.EntropyPoisson
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyContinuity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.DimensionTwo

noncomputable section

open _root_.Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

local instance surfaceDerivativeMeasurable : MeasurableSpace M := borel M
local instance surfaceDerivativeBorel : BorelSpace M := ⟨rfl⟩

theorem surfaceArea_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {t : Real} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => surfaceArea (S.metric s))
      (-totalScalarCurvature (S.metric t)) t := by
  have hv := Evolution.compact_ricciFlow_volumeVariation_on_regular S hS
    (fun _ _ => (1 : Real)) contMDiffOn_const ht
  have hsource :
      (fun s : Real => ∫ _x : M, (1 : Real)
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric s))) =
      fun s : Real => surfaceArea (S.metric s) := by
    funext s
    simp only [integral_const, smul_eq_mul, mul_one, surfaceArea]
  have hvalue :
      (∫ x : M, deriv (fun _ : Real => (1 : Real)) t - S.scalar t x * 1
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) =
      -totalScalarCurvature (S.metric t) := by
    simp only [deriv_const, mul_one, zero_sub, integral_neg,
      totalScalarCurvature, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
  rw [hsource, hvalue] at hv
  exact hv

section SurfaceEvolution

variable [I.Boundaryless]

omit [CompactSpace M] in
theorem surfaceScalar_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank Real E = 2) {t : Real} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (ΔG (I := I) (S.metric t) ⟨S.scalar t, scalarSmoothOfSolution S t⟩ x +
        (S.scalar t x) ^ 2) t := by
  have he : HasDerivAt (fun s => S.scalar s x)
      (Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x +
        2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x)) t :=
    ((scalar_curvature_evolution S hS) (⟨t, ht⟩ : D.RegularTime) x).hasDerivAt
      (D.regular_mem_nhds ht)
  have hlap : Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x =
      ΔG (I := I) (S.metric t) ⟨S.scalar t, scalarSmoothOfSolution S t⟩ x :=
    laplacianAt_eq_delta (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (scalarSmoothOfSolution S t) rfl x
  have hricci : S.ricci t x = metricRicciAt (I := I) (S.metric t) x := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply S t x
  have hreaction :
      2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) =
        (S.scalar t x) ^ 2 := by
    rw [hricci]
    exact two_mul_metricRicci_normSq_eq_scalar_sq_of_finrank_two
      (S.metric t) hdim x
  exact he.congr_deriv (congrArg₂ (fun a b : Real => a + b) hlap hreaction)

theorem totalScalarCurvature_hasDerivAt_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank Real E = 2) {t : Real} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => totalScalarCurvature (S.metric s)) 0 t := by
  have hjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M => S.scalar p.1 p.2) (D.regular ×ˢ Set.univ) :=
    (scalar_joint S hS).of_le (by decide)
  have hv := Evolution.compact_ricciFlow_volumeVariation_on_regular S hS S.scalar hjoint ht
  let R : C^∞⟮I, M; Real⟯ := ⟨S.scalar t, scalarSmoothOfSolution S t⟩
  have hvalue :
      (∫ x, deriv (fun s : Real => S.scalar s x) t - S.scalar t x * S.scalar t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) = 0 := by
    calc
      (∫ x, deriv (fun s : Real => S.scalar s x) t - S.scalar t x * S.scalar t x
          ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) =
          ∫ x, ΔG (I := I) (S.metric t) R x
            ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t)) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun x => ?_)
        change deriv (fun s : Real => S.scalar s x) t -
          S.scalar t x * S.scalar t x = ΔG (I := I) (S.metric t) R x
        rw [(surfaceScalar_hasDerivAt S hS hdim ht x).deriv]
        change ΔG (I := I) (S.metric t) R x + (S.scalar t x) ^ 2 -
          S.scalar t x * S.scalar t x = ΔG (I := I) (S.metric t) R x
        ring
      _ = 0 := integral_divergence_eq_zero_of_compact (I := I)
        (S.metric t) (gradG (I := I) (S.metric t) R)
  exact hv.congr_deriv hvalue

private theorem surfaceDerivative_scalarLogIntegral_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ s ∈ D.regular, ∀ x : M, 0 < S.scalar s x)
    {t : Real} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : Real => ∫ x, S.scalar s x * Real.log (S.scalar s x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric s)))
      (-(∫ x, normGradSqFun (I := I) (S.metric t) (S.scalar t) x /
          S.scalar t x ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) +
        ∫ x, (S.scalar t x) ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) t := by
  let g := S.metric t
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R : C^∞⟮I, M; Real⟯ := ⟨S.scalar t, scalarSmoothOfSolution S t⟩
  let volumeFinite : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hlogJoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => Real.log (S.scalar p.1 p.2)) (D.regular ×ˢ Set.univ) := by
    intro p hp
    exact ContDiffAt.comp_contMDiffWithinAt
      (x := p) (f := fun q : Real × M => S.scalar q.1 q.2)
      (Real.contDiffAt_log.2 (hpositive p.1 hp.1 p.2).ne')
      ((scalar_joint S hS) p hp)
  have hproductJoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M => S.scalar p.1 p.2 * Real.log (S.scalar p.1 p.2))
      (D.regular ×ˢ Set.univ) :=
    ((scalar_joint S hS).mul hlogJoint).of_le (by decide)
  have hv := Evolution.compact_ricciFlow_volumeVariation_on_regular S hS
    (fun s x => S.scalar s x * Real.log (S.scalar s x)) hproductJoint ht
  have hpoint : ∀ x : M,
      deriv (fun s : Real => S.scalar s x * Real.log (S.scalar s x)) t -
        S.scalar t x * (S.scalar t x * Real.log (S.scalar t x)) =
      Real.log (R x) * ΔG (I := I) g R x + ΔG (I := I) g R x + (R x) ^ 2 := by
    intro x
    have hd := surfaceScalar_hasDerivAt S hS hdim ht x
    have hp := hd.fun_mul (hd.log (hpositive t ht x).ne')
    rw [hp.deriv]
    change (ΔG (I := I) g R x + (R x) ^ 2) * Real.log (R x) +
        R x * ((ΔG (I := I) g R x + (R x) ^ 2) / R x) -
        R x * (R x * Real.log (R x)) =
      Real.log (R x) * ΔG (I := I) g R x + ΔG (I := I) g R x + (R x) ^ 2
    have hRne : R x ≠ 0 := (hpositive t ht x).ne'
    field_simp [hRne]
    ring
  have hLcont : Continuous (ΔG (I := I) g R) := (Δ_g_contMDiff g R).continuous
  have hlogcont : Continuous (fun x : M => Real.log (R x)) :=
    (contMDiff_log_metricScalarAt g (hpositive t ht)).continuous
  have hLint : Integrable (ΔG (I := I) g R) μ :=
    hLcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLogLint : Integrable (fun x : M => Real.log (R x) * ΔG (I := I) g R x) μ :=
    (hlogcont.mul hLcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR2int : Integrable (fun x : M => (R x) ^ 2) μ :=
    (R.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLapzero : (∫ x, ΔG (I := I) g R x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_compact (I := I) g (gradG (I := I) g R)
  have hGreen : (∫ x, Real.log (R x) * ΔG (I := I) g R x ∂μ) =
      -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) :=
    integral_log_metricScalarAt_mul_laplacian g (hpositive t ht)
  have hvalue :
      (∫ x, deriv (fun s : Real => S.scalar s x * Real.log (S.scalar s x)) t -
          S.scalar t x * (S.scalar t x * Real.log (S.scalar t x)) ∂μ) =
      -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) + ∫ x, (R x) ^ 2 ∂μ := by
    calc
      (∫ x, deriv (fun s : Real => S.scalar s x * Real.log (S.scalar s x)) t -
          S.scalar t x * (S.scalar t x * Real.log (S.scalar t x)) ∂μ) =
          ∫ x, Real.log (R x) * ΔG (I := I) g R x +
            ΔG (I := I) g R x + (R x) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = _ := by
        have hsplit := integral_add (hLogLint.add hLint) hR2int
        simp only [Pi.add_apply] at hsplit
        rw [hsplit, integral_add hLogLint hLint,
          hLapzero, hGreen, add_zero]
  exact hv.congr_deriv hvalue

end SurfaceEvolution

section StaticEntropyAlgebra

variable [Nonempty M]

theorem surfaceEntropy_eq_scalarLogIntegral_add
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    surfaceEntropy g =
      (∫ x, metricScalarAt (I := I) g x * Real.log (metricScalarAt (I := I) g x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        totalScalarCurvature g * Real.log (surfaceArea g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := fun x : M => metricScalarAt (I := I) g x
  let volumeFinite : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hRint : Integrable R μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlog : Continuous (fun x : M => Real.log (R x)) := by
    apply Continuous.log (metricScalar_smooth g).continuous
    exact fun x => (hpositive x).ne'
  have hRlogint : Integrable (fun x : M => R x * Real.log (R x)) μ :=
    ((metricScalar_smooth g).continuous.mul hlog).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAne : surfaceArea g ≠ 0 := (surfaceArea_pos g).ne'
  change (∫ x, R x * Real.log (R x * surfaceArea g) ∂μ) =
    (∫ x, R x * Real.log (R x) ∂μ) + (∫ x, R x ∂μ) * Real.log (surfaceArea g)
  calc
    (∫ x, R x * Real.log (R x * surfaceArea g) ∂μ) =
        ∫ x, R x * Real.log (R x) + R x * Real.log (surfaceArea g) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun x => ?_)
      change R x * Real.log (R x * surfaceArea g) =
        R x * Real.log (R x) + R x * Real.log (surfaceArea g)
      rw [Real.log_mul (hpositive x).ne' hAne]
      ring
    _ = _ := by
      rw [integral_add hRlogint (hRint.mul_const _), integral_mul_const]

private theorem surfaceDerivative_variance_identity
    (g : SmoothRiemannianMetric I M) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, (metricScalarAt (I := I) g x) ^ 2 ∂μ) -
        (totalScalarCurvature g) ^ 2 / surfaceArea g =
      ∫ x, (metricScalarAt (I := I) g x - meanScalarCurvature g) ^ 2 ∂μ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := fun x : M => metricScalarAt (I := I) g x
  let A := surfaceArea g
  let C := totalScalarCurvature g
  let r := meanScalarCurvature g
  let Q := ∫ x, (R x) ^ 2 ∂μ
  let volumeFinite : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hRint : Integrable R μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR2int : Integrable (fun x : M => (R x) ^ 2) μ :=
    ((metricScalar_smooth g).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAne : A ≠ 0 := (surfaceArea_pos g).ne'
  have hExpand : (∫ x, (R x - r) ^ 2 ∂μ) = Q - 2 * r * C + A * r ^ 2 := by
    calc
      (∫ x, (R x - r) ^ 2 ∂μ) =
          ∫ x, (R x) ^ 2 - (2 * r) * R x + r ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun x => by ring))
      _ = Q - 2 * r * C + A * r ^ 2 := by
        have hsplit := integral_add (hR2int.sub (hRint.const_mul (2 * r)))
          (integrable_const (r ^ 2))
        simp only [Pi.sub_apply] at hsplit
        rw [hsplit,
          integral_sub hR2int (hRint.const_mul _), integral_const_mul,
          integral_const, smul_eq_mul]
        rfl
  change Q - C ^ 2 / A = ∫ x, (R x - r) ^ 2 ∂μ
  rw [hExpand]
  change Q - C ^ 2 / A = Q - 2 * (C / A) * C + A * (C / A) ^ 2
  field_simp [hAne]
  ring

end StaticEntropyAlgebra

section EntropyDerivative

variable [I.Boundaryless] [Nonempty M]

theorem surfaceEntropy_hasDerivAt_first
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ s ∈ D.regular, ∀ x : M, 0 < S.scalar s x)
    {t : Real} (ht : t ∈ D.regular) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) (S.metric t)
    let R := S.scalar t
    let r := meanScalarCurvature (S.metric t)
    HasDerivAt (fun s => surfaceEntropy (S.metric s))
      (-(∫ x, normGradSqFun (I := I) (S.metric t) R x / R x ∂μ) +
        ∫ x, (R x - r) ^ 2 ∂μ) t := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (S.metric t)
  let R := S.scalar t
  let r := meanScalarCurvature (S.metric t)
  let A := fun s : Real => surfaceArea (S.metric s)
  let C := fun s : Real => totalScalarCurvature (S.metric s)
  let J := fun s : Real => ∫ x, S.scalar s x * Real.log (S.scalar s x)
    ∂(riemannianVolumeMeasure (I := I) (M := M) (S.metric s))
  let F := ∫ x, normGradSqFun (I := I) (S.metric t) R x / R x ∂μ
  let Q := ∫ x, (R x) ^ 2 ∂μ
  let V := ∫ x, (R x - r) ^ 2 ∂μ
  have hA : HasDerivAt A (-C t) t := surfaceArea_hasDerivAt S hS ht
  have hC : HasDerivAt C 0 t := totalScalarCurvature_hasDerivAt_zero S hS hdim ht
  have hJ : HasDerivAt J (-F + Q) t :=
    surfaceDerivative_scalarLogIntegral_hasDerivAt S hS hdim hpositive ht
  have hAne : A t ≠ 0 := (surfaceArea_pos (S.metric t)).ne'
  have hVariance : Q - (C t) ^ 2 / A t = V :=
    surfaceDerivative_variance_identity (S.metric t)
  have hsum := hJ.add (hC.mul (hA.log hAne))
  have hcoefficient : (-F + Q) + (0 * Real.log (A t) + C t * (-C t / A t)) =
      -F + V := by
    rw [← hVariance]
    ring
  have hsum' : HasDerivAt (fun s => J s + C s * Real.log (A s)) (-F + V) t :=
    hsum.congr_deriv hcoefficient
  have heventual : (fun s => surfaceEntropy (S.metric s)) =ᶠ[𝓝 t]
      (fun s => J s + C s * Real.log (A s)) := by
    filter_upwards [D.regular_isOpen.mem_nhds ht] with s hs
    exact surfaceEntropy_eq_scalarLogIntegral_add (S.metric s) (hpositive s hs)
  exact hsum'.congr_of_eventuallyEq heventual

end EntropyDerivative

end

end DifferentialGeometry.RicciFlow.DimensionTwo
