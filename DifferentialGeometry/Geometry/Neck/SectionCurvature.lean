import DifferentialGeometry.Geometry.Curvature.RestrictedRoundCylinderSectional
import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import DifferentialGeometry.Geometry.Neck.SpatialChart
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Metric.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Topology.Homotopy.LoopModel
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Geometry.Curvature.PositiveSectional
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

theorem NormalizedNeck.metricRm04_chart_horizontal_pos
    (N : NormalizedNeck g δ k) (hδ : δ < 1 / 1000) (hk : 2 ≤ k)
    (x : neckBuffer δ) (hx : x ∈ neckClosedTest δ)
    (u v : TangentSpace (𝓡 2) x.val.1)
    (hu : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 u u = 1)
    (hv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 v v = 1)
    (huv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 u v = 0) :
    0 < metricRm04StandardAt g (N.chart x)
      (mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (v, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (v, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0)) := by
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m N.normalizedMetric
      ((Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)).restrictOpen (neckBuffer δ))
      ((Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)).restrictOpen (neckBuffer δ)) x ≤ δ := by
    intro m hm
    rw [← roundCylinderMetric_eq_geometry]
    exact (derivNorm_le_sup (isCompact_neckClosedTest δ) (hm.trans hk) _ _ _ hx).trans N.closeness.le
  have hLI : LinearIndependent ℝ ![u, v] :=
    DifferentialGeometry.Geometry.tangent_pair_linearIndependent_of_orthonormal
      (g := Geometry.roundMetric (E := ThreeSpace) (n := 2))
      (x := x.val.1) (v := u) (w := v) hu hv huv
  have hLIpair : LinearIndependent ℝ
      ![((u, 0) : TangentSpace NeckCylinderModel x),
        ((v, 0) : TangentSpace NeckCylinderModel x)] := by
    have hmap := hLI.map'
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (fun a b h => by
        change (a, 0) = (b, 0) at h
        simpa using h))
    have hfam : (fun i => (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
        (![u, v] i)) =
        ![((u, 0) : TangentSpace NeckCylinderModel x),
          ((v, 0) : TangentSpace NeckCylinderModel x)] := by
      funext i
      fin_cases i <;> rfl
    change LinearIndependent ℝ (fun i =>
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (![u, v] i)) at hmap
    rw [hfam] at hmap
    exact hmap
  have hgram : 0 < N.normalizedMetric.inner x (u, 0) (u, 0) *
      N.normalizedMetric.inner x (v, 0) (v, 0) -
      (N.normalizedMetric.inner x (u, 0) (v, 0)) ^ 2 :=
    DifferentialGeometry.Geometry.gram_determinant_pos
      N.normalizedMetric x (u, 0) (v, 0) hLIpair
  have hlower := metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    (neckBuffer δ) N.normalizedMetric x hδ.le hsmall u v
  have hpos : 0 < metricRm04StandardAt N.normalizedMetric x
      (u, 0) (v, 0) (v, 0) (u, 0) := by
    nlinarith [hlower, hgram]
  have hlocal : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ N.chart := fun y =>
    Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (N.chart_smooth.isImmersion.isImmersionAt y)
  have heq : N.normalizedMetric = localPullMetric (scaleMetric N.scale N.scale_pos g) N.chart hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, scaleMetric_inner, N.normalized_inner]
  rw [heq] at hpos
  erw [metricRm04StandardAt_localPullMetric, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale] at hpos
  exact (mul_pos_iff_of_pos_left N.scale_pos).mp hpos

private def neckCentralSection (hδ : 0 < δ) (y : Sphere 2) : neckBuffer δ :=
  ⟨(y, 0), by have := inv_pos.mpr hδ; constructor <;> linarith⟩

private theorem mfderiv_neckCentralSection (hδ : 0 < δ) (y : Sphere 2)
    (u : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) NeckCylinderModel (neckCentralSection hδ) y u = (u, 0) := by
  have hs : (Subtype.val : neckBuffer δ → NeckCylinder) ∘ neckCentralSection hδ =
      fun z : Sphere 2 => (z, (0 : ℝ)) := rfl
  have hder := DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓡 2) (J := NeckCylinderModel)
    (neckCentralSection hδ) y
  change mfderiv (𝓡 2) NeckCylinderModel (Subtype.val ∘ neckCentralSection hδ) y = _ at hder
  rw [hs, mfderiv_prod_left] at hder
  exact congrArg (fun L => L u) hder.symm

theorem NormalizedNeck.exists_metricRm04_centralSphere_pos
    (N : NormalizedNeck g δ k) (hδ : δ < 1 / 1000) (hk : 2 ≤ k)
    (y : Sphere 2) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    ∃ u v : TangentSpace (𝓡 2) y,
      0 < metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  dsimp only
  let F : Sphere 2 → neckBuffer δ := neckCentralSection N.delta_pos
  let x : neckBuffer δ := F y
  have hx : x ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    have hp := (inv_pos.mpr N.delta_pos).le
    exact ⟨neg_nonpos.mpr hp, hp⟩
  obtain ⟨basis, hB⟩ := Tensor0SBundle.exists_orthonormal_basis
    (Geometry.roundMetric (E := ThreeSpace) (n := 2)) y
  let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y)) := ⟨0, by change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)); simp⟩
  let j : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y)) := ⟨1, by change 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)); simp⟩
  have hu : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis i) (basis i) = 1 := by
    simpa using hB i i
  have hv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis j) (basis j) = 1 := by
    simpa using hB j j
  have huv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis i) (basis j) = 0 := by
    have hij : i ≠ j := by intro hij; have := congrArg Fin.val hij; norm_num [i, j] at this
    simpa only [hij, ite_false] using hB i j
  have hpos := N.metricRm04_chart_horizontal_pos hδ hk x hx (basis i) (basis j) hu hv huv
  have hF : ContMDiff (𝓡 2) NeckCylinderModel ∞ F := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (neckBuffer δ) F).mp
    exact contMDiff_id.prodMk contMDiff_const
  have hd (u : TangentSpace (𝓡 2) y) :
      mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u =
        mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0) := by
    rw [mfderiv_comp_apply y (N.chart_smooth.contMDiff.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)), mfderiv_neckCentralSection]
    rfl
  refine ⟨basis i, basis j, ?_⟩
  change 0 < metricRm04StandardAt g ((N.chart ∘ F) y)
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis i))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis j))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis j))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis i))
  rw [hd, hd]
  exact hpos

theorem NormalizedNeck.metricRm04_chart_lower_bound_of_normalized
    (N : NormalizedNeck g δ k) (x : neckBuffer δ) (c : ℝ)
    (u v : TangentSpace NeckCylinderModel x)
    (hbound : c * (N.normalizedMetric.inner x u u * N.normalizedMetric.inner x v v -
        (N.normalizedMetric.inner x u v) ^ 2) ≤
      metricRm04StandardAt N.normalizedMetric x u v v u) :
    c * N.scale *
      (g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u) *
        g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v) -
        (g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)) ^ 2) ≤
      metricRm04StandardAt g (N.chart x)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u) := by
  have hlocal : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ N.chart := fun y =>
    Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (N.chart_smooth.isImmersion.isImmersionAt y)
  have heq : N.normalizedMetric =
      localPullMetric (scaleMetric N.scale N.scale_pos g) N.chart hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, scaleMetric_inner, N.normalized_inner]
  have hRm : metricRm04StandardAt N.normalizedMetric x u v v u =
      N.scale * metricRm04StandardAt g (N.chart x)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u) := by
    exact (congrArg (fun h => metricRm04StandardAt h x u v v u) heq).trans
      ((metricRm04StandardAt_localPullMetric
        (scaleMetric N.scale N.scale_pos g) N.chart hlocal x u v v u).trans
        (DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale N.scale N.scale_pos g (N.chart x)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u)))
  rw [hRm, N.normalized_inner, N.normalized_inner, N.normalized_inner] at hbound
  apply (mul_le_mul_iff_right₀ N.scale_pos).mp
  convert hbound using 1
  first | rfl | ring

theorem NormalizedNeck.metricRm04_centralSphere_lower_bound_of_normalized
    (N : NormalizedNeck g δ k) (c : ℝ) (y : Sphere 2)
    (u v : TangentSpace (𝓡 2) y)
    (hbound : ∀ (x : neckBuffer δ), x ∈ neckClosedTest δ →
      ∀ (a b : TangentSpace (𝓡 2) x.val.1),
      c * (N.normalizedMetric.inner x (a, 0) (a, 0) *
          N.normalizedMetric.inner x (b, 0) (b, 0) -
          (N.normalizedMetric.inner x (a, 0) (b, 0)) ^ 2) ≤
        metricRm04StandardAt N.normalizedMetric x (a, 0) (b, 0) (b, 0) (a, 0)) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    c * N.scale *
      (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y u) *
        g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y v)
          (mfderiv (𝓡 2) ThreeModel f y v) -
        (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y v)) ^ 2) ≤
      metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  dsimp only
  let F : Sphere 2 → neckBuffer δ := neckCentralSection N.delta_pos
  let x : neckBuffer δ := F y
  have hx : x ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    have hp := (inv_pos.mpr N.delta_pos).le
    exact ⟨neg_nonpos.mpr hp, hp⟩
  have hF : ContMDiff (𝓡 2) NeckCylinderModel ∞ F := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (neckBuffer δ) F).mp
    exact contMDiff_id.prodMk contMDiff_const
  have hd (a : TangentSpace (𝓡 2) y) :
      mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y a =
        mfderiv NeckCylinderModel ThreeModel N.chart x (a, 0) := by
    rw [mfderiv_comp_apply y (N.chart_smooth.contMDiff.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)), mfderiv_neckCentralSection]
    rfl
  change c * N.scale *
      (g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u) *
        g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v) -
        (g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)) ^ 2) ≤
      metricRm04StandardAt g ((N.chart ∘ F) y)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
  rw [hd, hd]
  exact N.metricRm04_chart_lower_bound_of_normalized x c (u, 0) (v, 0) (hbound x hx u v)

theorem NormalizedNeck.metricRm04_centralSphere_lower_bound
    (N : NormalizedNeck g δ k) (hδ : δ ≤ 1 / 1000) (hk : 2 ≤ k)
    (y : Sphere 2) (u v : TangentSpace (𝓡 2) y) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    (N.scale / 16) *
      (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y u) *
        g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y v)
          (mfderiv (𝓡 2) ThreeModel f y v) -
        (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y v)) ^ 2) ≤
      metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  have hbound : ∀ (x : neckBuffer δ), x ∈ neckClosedTest δ →
      ∀ (a b : TangentSpace (𝓡 2) x.val.1),
      (1 / 16 : ℝ) * (N.normalizedMetric.inner x (a, 0) (a, 0) *
          N.normalizedMetric.inner x (b, 0) (b, 0) -
          (N.normalizedMetric.inner x (a, 0) (b, 0)) ^ 2) ≤
        metricRm04StandardAt N.normalizedMetric x (a, 0) (b, 0) (b, 0) (a, 0) := by
    intro x hx a b
    apply metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
      (neckBuffer δ) N.normalizedMetric x hδ _ a b
    intro m hm
    rw [← roundCylinderMetric_eq_geometry]
    exact (derivNorm_le_sup (isCompact_neckClosedTest δ) (hm.trans hk) _ _ _ hx).trans N.closeness.le
  have h := N.metricRm04_centralSphere_lower_bound_of_normalized (1 / 16) y u v hbound
  have heq : (1 / 16 : ℝ) * N.scale = N.scale / 16 := by ring
  simpa only [heq] using h

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
