module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Cylinder
public import DifferentialGeometry.Geometry.Curvature.ScalarStability
public import DifferentialGeometry.Geometry.Curvature.RicciSharpUniformPerturbation
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TruncatedNeck
public import DifferentialGeometry.Analysis.LinearAlgebra.TraceBound
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry (roundMetric roundMetric_ricciTensor)
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Geometry.Neck

universe u

theorem _root_.DifferentialGeometry.Geometry.Neck.CylinderReference.metric_eq_cylinderReferenceMetric (C : CylinderReference) {s : ℝ}
    (hs : s ≤ 0) : C.metric s = cylinderReferenceMetric s := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [C.inner_eq s hs, cylinderReferenceMetric_inner s hs]

theorem _root_.DifferentialGeometry.Geometry.Curvature.sqrt_inner_ricciSharp_cylinderReferenceMetric_le {s : ℝ} (hs : s ≤ 0) (y : Cylinder)
    (v : TangentSpace CylinderModel y) :
    Real.sqrt ((cylinderReferenceMetric s).inner y (ricciSharp (cylinderReferenceMetric s) y v)
        (ricciSharp (cylinderReferenceMetric s) y v)) ≤
      (1 / 2) * Real.sqrt ((cylinderReferenceMetric s).inner y v v) := by
  let g := cylinderReferenceMetric s
  let u : TangentSpace CylinderModel y := (v.1, 0)
  have hc : 0 < 2 * (1 - s) := by linarith
  have he : ricciSharp g y v = (2 * (1 - s))⁻¹ • u := by
    refine (ricciSharp_cylinderReferenceMetric hs y v).trans ?_
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = (2 * (1 - s))⁻¹ * 0
      ring
  have hn : Real.sqrt (g.inner y u u) ≤ Real.sqrt (g.inner y v v) := by
    apply Real.sqrt_le_sqrt
    rw [cylinderReferenceMetric_inner s hs, cylinderReferenceMetric_inner s hs]
    nlinarith [sq_nonneg v.2]
  have hcoef : |(2 * (1 - s))⁻¹| ≤ 1 / 2 := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    rw [inv_le_comm₀ hc (by norm_num)]
    linarith
  change Real.sqrt (g.inner y (ricciSharp g y v) (ricciSharp g y v)) ≤
    (1 / 2) * Real.sqrt (g.inner y v v)
  calc
    _ = Real.sqrt (g.inner y ((2 * (1 - s))⁻¹ • u) ((2 * (1 - s))⁻¹ • u)) := by rw [he]
    _ = |(2 * (1 - s))⁻¹| * Real.sqrt (g.inner y u u) :=
      DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul g y _ u
    _ ≤ (1 / 2) * Real.sqrt (g.inner y v v) :=
      mul_le_mul hcoef hn (Real.sqrt_nonneg _) (by norm_num)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] {D : RealTimeInterval}
  {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps depth t : ℝ} {x : M}

theorem TruncatedNeck.abs_scalar_center_sub_le (nk : TruncatedNeck S eps depth x t) {r : ℝ}
    (hr : r ∈ Icc (-depth) 0) :
    |(S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) x - (1 - r)⁻¹| ≤ 2400 * eps := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps < 1 / 11 := nk.eps_small
  let O : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen CylinderModel O.isOpen)
  let f : O → M := fun z => nk.map z.val
  have hf : IsLocalDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel ∞ f := by
    intro z
    exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val O z).comp Topology.Manifold.ThreeSpaceModel M
      (nk.map.isLocalDiffeomorphAt CylinderModel Topology.Manifold.ThreeSpaceModel ∞ (nk.domain z.property))
  have hfd (z : O) (v : TangentSpace CylinderModel z) :
      mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel f z v = mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map z.val v := by
    change mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel (nk.map ∘ (Subtype.val : O → Cylinder)) z v = _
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
        (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map z.val v) (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map z.val w) := by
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
    have hh := sqrt_inner_ricciSharp_cylinderReferenceMetric_le hr.2 (y : Cylinder) v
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
    change metricScalarAt (scaleMetric Q hQ (S.base.metric (parabolicTime t Q r)))
      (nk.map (nk.center, 0)) = _
    rw [metricScalarAt_scaleMetric, nk.center_eq]
    rfl
  have hRscalar : metricScalarAt gRef y = (1 - r)⁻¹ := by
    change metricScalarAt ((nk.cylinder.metric r).restrictOpen O) y = _
    rw [metricScalarAt_restrictOpen, hcyl]
    exact cylinderReferenceMetric_scalar r hr.2 _
  rw [hGscalar, hRscalar] at htrace
  change |Q⁻¹ * S.scalar (t + r / Q) x - (1 - r)⁻¹| ≤ 2400 * eps
  exact htrace

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
