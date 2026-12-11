module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Curvature.Cylinder
public import DifferentialGeometry.Geometry.Curvature.ScalarStability
public import DifferentialGeometry.Geometry.Curvature.RicciSharpUniformPerturbation
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceMetric
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TruncatedNeck
public import DifferentialGeometry.Analysis.LinearAlgebra.TraceBound
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry (roundMetric roundMetric_ricciTensor)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps depth t : ℝ} {x : M}

theorem TruncatedNeck.abs_scalar_center_sub_le (nk : TruncatedNeck S D eps depth x t) {r : ℝ}
    (hr : r ∈ Icc (-depth) 0) :
    |(S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) x - (1 - r)⁻¹| ≤ 2400 * eps := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps < 1 / 11 := nk.eps_small
  let O : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen CylinderModel O.isOpen)
  let f : O → M := fun z => nk.map z.val
  have hf : IsLocalDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f := by
    intro z
    exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val O z).comp DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
      (nk.map.isLocalDiffeomorphAt CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (nk.domain z.property))
  have hfd (z : O) (v : TangentSpace CylinderModel z) :
      mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f z v = mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val v := by
    change mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map ∘ (Subtype.val : O → Cylinder)) z v = _
    have hd := (nk.map.contMDiffOn_toFun.contMDiffAt
      (nk.map.open_source.mem_nhds (nk.domain z.property))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp z hd
      (DifferentialGeometry.hasMFDerivAt_subtype_val O z).mdifferentiableAt]
    simp only [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
  let G : SmoothRiemannianMetric CylinderModel O :=
    localPullMetric (rescaledMetric S t Q hQ r) f hf
  have hG (z : O) (v w : TangentSpace CylinderModel z) :
      G.inner z v w = (rescaledMetric S t Q hQ r).inner (nk.map z.val)
        (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val v) (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val w) := by
    change (localPullMetric (rescaledMetric S t Q hQ r) f hf).inner z v w = _
    rw [localPullMetric_inner, hfd, hfd]
  let gRef : SmoothRiemannianMetric CylinderModel O := (nk.cylinder.metric r).restrictOpen O
  let y : O := ⟨(nk.center, 0), mem_univ _, neg_lt_zero.mpr (inv_pos.mpr heps0),
    inv_pos.mpr heps0⟩
  have horder : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hinv : (2 : ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps0).2
      linarith only [heps1]
    exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  have hclose : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k G gRef gRef y ≤ eps := by
    intro k hk
    calc
      metricDerivNorm k G gRef gRef y = _ :=
        nk.comparison.metricDerivNorm_of_local_metric O subset_rfl r G hG k y
      _ ≤ eps :=
        nk.comparison.close k 0 (by simpa using hk.trans horder) r hr y.val y.property
  have hcyl : nk.cylinder.metric r = cylinderReferenceMetric r :=
    nk.cylinder.metric_eq_cylinderReferenceMetric hr.2
  have hrefSharp (w : TangentSpace CylinderModel y) :
      ricciSharp gRef y w = ricciSharp (nk.cylinder.metric r) (y : Cylinder) w := by
    have hh := ricciSharp_restrictOpen (nk.cylinder.metric r) O y w
    rw [mfderiv_subtype_val] at hh
    exact hh
  have hrefBound (v : TangentSpace CylinderModel y) :
      Real.sqrt (gRef.inner y (ricciSharp gRef y v) (ricciSharp gRef y v)) ≤
        (1 / 2) * Real.sqrt (gRef.inner y v v) := by
    have hh :=
      DifferentialGeometry.Geometry.Neck.sqrt_inner_ricciSharp_cylinderReferenceMetric_le
        hr.2 (y : Cylinder) v
    rw [← hcyl] at hh
    change Real.sqrt ((nk.cylinder.metric r).inner (y : Cylinder) (ricciSharp gRef y v)
        (ricciSharp gRef y v)) ≤ (1 / 2) * Real.sqrt ((nk.cylinder.metric r).inner
          (y : Cylinder) v v)
    rw [hrefSharp]
    exact hh
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  have htrace := abs_metricScalar_sub_le_of_small_metric_derivatives
    G gRef y heps0 heps1 hdim hclose hrefBound
  have hGscalar : metricScalarAt G y = Q⁻¹ * S.scalar (t + r / Q) x := by
    change metricScalarAt (localPullMetric (rescaledMetric S t Q hQ r) f hf) y = _
    rw [metricScalarAt_localPull]
    change metricScalarAt (scaleMetric Q hQ (S.metric (parabolicTime t Q r)))
      (nk.map (nk.center, 0)) = _
    rw [metricScalarAt_scaleMetric, nk.center_eq]
    rfl
  have hRscalar : metricScalarAt gRef y = (1 - r)⁻¹ := by
    change metricScalarAt ((nk.cylinder.metric r).restrictOpen O) y = _
    rw [RicciRestriction.metricScalarAt_restrictOpen, hcyl]
    exact cylinderReferenceMetric_scalar r hr.2 _
  rw [hGscalar, hRscalar] at htrace
  change |Q⁻¹ * S.scalar (t + r / Q) x - (1 - r)⁻¹| ≤ 2400 * eps
  exact htrace

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
