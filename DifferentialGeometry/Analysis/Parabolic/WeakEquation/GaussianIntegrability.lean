module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficients
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.SpatialLp
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.GaussianCoordinates
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Holder
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instMeasurableSpaceGaussianIntegrability : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩


private theorem integrable_toEuclidean_chartGaussianResidual
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) D g) (α : M)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩt : closure Ω ⊆ chartTargetEuclid (I := I) α)
    {f u : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn (Icc a b ×ˢ closure Ω)
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => f (q.1, (toEuclidean (E := E)).symm q.2)))
    (hu : LocallyLipschitzOn (Icc a b ×ˢ closure Ω)
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => u (q.1, (toEuclidean (E := E)).symm q.2)))
    {φ : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
      u (q.1, (toEuclidean (E := E)).symm q.2) *
      (fderiv ℝ φ q (1, 0) +
        ∑ i, ∑ j, invGramOnEuclid (I := I) (g q.1) α i j q.2 *
          fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
            (EuclideanSpace.single j 1) *
          fderiv ℝ φ q (0, EuclideanSpace.single i 1)))
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  have hρ : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2)
      (Icc a b ×ˢ closure Ω) :=
    (Dirichlet.densityOnEuclid_family_continuousOn (G := G) hg hreg α).mono
      (_root_.Set.prod_mono Subset.rfl hΩt)
  have hA (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => invGramOnEuclid (I := I) (g q.1) α i j q.2)
        (Icc a b ×ˢ closure Ω) :=
    (Dirichlet.invGramOnEuclid_family_continuousOn (G := G) hg hreg α i j).mono
      (_root_.Set.prod_mono Subset.rfl hΩt)
  have htime : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
        u (q.1, (toEuclidean (E := E)).symm q.2) * fderiv ℝ φ q (1, 0))
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have htest : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ φ q (1, 0))
        (Icc a b ×ˢ closure Ω) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const |>.continuousOn
    have hc : ContinuousOn
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
          u (q.1, (toEuclidean (E := E)).symm q.2) * fderiv ℝ φ q (1, 0))
        (Icc a b ×ˢ closure Ω) :=
      (hρ.mul hu.continuousOn).mul htest
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod hΩc)).mono_set
      (_root_.Set.prod_mono Subset.rfl subset_closure)
  have hterm (i j : Fin (Module.finrank ℝ E)) : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
        u (q.1, (toEuclidean (E := E)).symm q.2) *
        invGramOnEuclid (I := I) (g q.1) α i j q.2 *
        fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
          (EuclideanSpace.single j 1) *
        fderiv ℝ φ q (0, EuclideanSpace.single i 1))
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have hdf : MemLp
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
          (EuclideanSpace.single j 1)) 1
        ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) :=
      memLp_spatial_fderiv_of_locallyLipschitzOn hΩ hΩc hf 1 j
    have htest : ContinuousOn
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ φ q (0, EuclideanSpace.single i 1))
        (Icc a b ×ˢ closure Ω) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const |>.continuousOn
    have hc : ContinuousOn
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
          u (q.1, (toEuclidean (E := E)).symm q.2) *
          invGramOnEuclid (I := I) (g q.1) α i j q.2 *
          fderiv ℝ φ q (0, EuclideanSpace.single i 1))
        (Icc a b ×ˢ closure Ω) :=
      ((hρ.mul hu.continuousOn).mul (hA i j)).mul htest
    have hcMem : MemLp
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
          u (q.1, (toEuclidean (E := E)).symm q.2) *
          invGramOnEuclid (I := I) (g q.1) α i j q.2 *
          fderiv ℝ φ q (0, EuclideanSpace.single i 1)) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
      rw [Measure.prod_restrict]
      exact (hc.memLp_top_of_subset_isCompact (isCompact_Icc.prod hΩc)
        (measurableSet_Icc.prod hΩ.measurableSet) (_root_.Set.prod_mono Subset.rfl subset_closure))
    apply (memLp_one_iff_integrable.mp (hdf.fun_mul (r := 1) hcMem)).congr
    exact Filter.Eventually.of_forall fun q =>
      (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  have hgrad : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g q.1) α q.2 *
        u (q.1, (toEuclidean (E := E)).symm q.2) *
        (∑ i, ∑ j, invGramOnEuclid (I := I) (g q.1) α i j q.2 *
          fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
            (EuclideanSpace.single j 1) *
          fderiv ℝ φ q (0, EuclideanSpace.single i 1)))
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have hs : Integrable
        (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => ∑ i, ∑ j, densityOnEuclid (I := I) (g q.1) α q.2 *
          u (q.1, (toEuclidean (E := E)).symm q.2) *
          (invGramOnEuclid (I := I) (g q.1) α i j q.2 *
            fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
              (EuclideanSpace.single j 1) *
            fderiv ℝ φ q (0, EuclideanSpace.single i 1)))
        ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
      apply integrable_finsetSum Finset.univ
      intro i _
      apply integrable_finsetSum Finset.univ
      intro j _
      simpa only [mul_assoc] using hterm i j
    apply hs.congr
    apply Filter.Eventually.of_forall
    intro q
    simp only [Finset.mul_sum]
  apply (htime.add hgrad).congr
  exact Filter.Eventually.of_forall fun q => (mul_add _ _ _).symm

theorem integrable_chartGaussianResidual_of_locallyLipschitzOn
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) D g) (α : M)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩt : closure Ω ⊆ chartTargetEuclid (I := I) α)
    {f u : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn (Icc a b ×ˢ closure Ω)
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => f (q.1, (toEuclidean (E := E)).symm q.2)))
    (hu : LocallyLipschitzOn (Icc a b ×ˢ closure Ω)
      (fun q : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => u (q.1, (toEuclidean (E := E)).symm q.2)))
    {φ : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun z : ℝ × E => chartDensity (I := I) (g z.1) α
        ((extChartAt I α).symm z.2) * u z *
      (deriv (fun t => φ (t, (toEuclidean (E := E)) z.2)) z.1 +
        chartGradientBilin (I := I) (g z.1) α ((extChartAt I α).symm z.2)
          (fderiv ℝ (fun y => f (z.1, y)) z.2)
          (fderiv ℝ (fun y => φ (z.1, (toEuclidean (E := E)) y)) z.2)))
      ((volume.restrict (Ioc a b)).prod
        ((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' Ω))) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let T : (ℝ × E) ≃L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (toEuclidean (E := E))
  have hspace : MeasurePreserving (toEuclidean (E := E))
      (modelHaar (E := E)) volume :=
    ⟨(toEuclidean (E := E)).continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have hspaceR := hspace.restrict_preimage_emb
    (toEuclidean (E := E)).toHomeomorph.measurableEmbedding Ω
  have hT : MeasurePreserving T
      ((volume.restrict (Icc a b)).prod
        ((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' Ω)))
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) :=
    (MeasurePreserving.id (volume.restrict (Icc a b))).prod hspaceR
  let R : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ := fun q => densityOnEuclid (I := I) (g q.1) α q.2 *
    u (q.1, (toEuclidean (E := E)).symm q.2) *
    (fderiv ℝ φ q (1, 0) +
      ∑ i, ∑ j, invGramOnEuclid (I := I) (g q.1) α i j q.2 *
        fderiv ℝ (fun y => f (q.1, (toEuclidean (E := E)).symm y)) q.2
          (EuclideanSpace.single j 1) *
        fderiv ℝ φ q (0, EuclideanSpace.single i 1))
  have hRV : Integrable R ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) :=
    integrable_toEuclidean_chartGaussianResidual D g hg α hreg hΩ hΩc hΩt hf hu hφ
  have hRT : Integrable (R ∘ T)
      ((volume.restrict (Icc a b)).prod
        ((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' Ω))) :=
    (hT.integrable_comp_emb T.toHomeomorph.measurableEmbedding).mpr hRV
  apply hRT.congr
  apply Filter.Eventually.of_forall
  intro z
  have hd := hφ.differentiable (by simp) (z.1, (toEuclidean (E := E)) z.2)
  have ht : deriv (fun t => φ (t, (toEuclidean (E := E)) z.2)) z.1 =
      fderiv ℝ φ (z.1, (toEuclidean (E := E)) z.2) (1, 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using
      (hd.hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_left z.1 ((toEuclidean (E := E)) z.2))).hasDerivAt.deriv
  have hs (i : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => φ (z.1, y)) ((toEuclidean (E := E)) z.2)
          (EuclideanSpace.single i 1) =
        fderiv ℝ φ (z.1, (toEuclidean (E := E)) z.2)
          (0, EuclideanSpace.single i 1) := by
    have heq : fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => φ (z.1, y)) ((toEuclidean (E := E)) z.2) =
        (fderiv ℝ φ (z.1, (toEuclidean (E := E)) z.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
      (hd.hasFDerivAt.comp ((toEuclidean (E := E)) z.2)
        (hasFDerivAt_prodMk_right z.1 ((toEuclidean (E := E)) z.2))).fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun L : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq
  have hgrad := chartGradientBilin_fderiv_toEuclidean (g z.1) α
    (fun y => f (z.1, y)) (fun y : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => φ (z.1, y)) z.2
  simpa only [R, T, Function.comp_def, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, densityOnEuclid,
    ContinuousLinearEquiv.symm_apply_apply, ht, hs] using
      (congrArg (fun r => chartDensity (g z.1) α ((extChartAt I α).symm z.2) * u z *
        (fderiv ℝ φ (z.1, (toEuclidean (E := E)) z.2) (1, 0) + r)) hgrad).symm

end DifferentialGeometry.Analysis.Parabolic
