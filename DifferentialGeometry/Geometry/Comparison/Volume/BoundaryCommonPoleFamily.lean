module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorEquation
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalPhaseSeed
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleFlowFamily
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryChartDistance
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_common_pole_family (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, (v, t) ∈ V := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  have hp : I.IsBoundaryPoint p := by
    change extChartAt I p p ∈ frontier (range I)
    rw [hb, ← range_modelBoundaryParam I]
    exact mem_range_self b
  obtain ⟨G, hcomplete, O, hpO, hOtarget, hG⟩ := exists_boundary_complete_chart g p hp
  let y := extChartAt I p p
  let F : E × ℝ → E := fun q => boundaryPoleFlowFamily G y q.1 q.2
  let D : Set (E × ℝ) := {q | ((⟨y, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
    G.geodesicFlowDomain}
  obtain ⟨hDopen, hF⟩ := boundaryPoleFlowFamily_smooth G y
  let S : Set E := (O : Set E) ∩ interior (extChartAt I p).target
  let V : Opens (E × ℝ) := ⟨D ∩ F ⁻¹' S,
    hF.continuousOn.isOpen_inter_preimage hDopen (O.isOpen.inter isOpen_interior)⟩
  have hbirth (v : E)
      (hin : ∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
        v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, (v, t) ∈ V := by
    obtain ⟨hzero, hder⟩ := boundaryPoleFlowFamily_initial G y v
    obtain ⟨ε, hε, henter⟩ := eventually_model_interior_of_inward_derivative b v
      (boundaryPoleFlowFamily G y v) (hzero.trans hb) hder hin
    have htarget : ∀ᶠ t in 𝓝 (0 : ℝ),
        boundaryPoleFlowFamily G y v t ∈
          (O : Set E) ∩ (I.symm ⁻¹' (chartAt H p).target) := by
      apply hder.continuousAt.preimage_mem_nhds
      rw [hzero]
      exact inter_mem (O.isOpen.mem_nhds hpO)
        (((chartAt H p).open_target.preimage I.continuous_symm).mem_nhds (hOtarget hpO))
    have hdomain : ∀ᶠ t in 𝓝 (0 : ℝ), (v, t) ∈ D :=
      (hDopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (G.mem_geodesicFlowDomain_zero (r := ⊤) le_top
          (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (htarget.and hdomain)
    refine ⟨min ε r, lt_min hε hr, ?_⟩
    intro t ht
    have htr : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_right ε r)
    have hti : boundaryPoleFlowFamily G y v t ∈ interior (range I) :=
      henter t ⟨ht.1, ht.2.trans_le (min_le_left ε r)⟩
    refine ⟨(hball htr).2, (hball htr).1.1, ?_⟩
    rw [extChartAt_target, interior_inter,
      ((chartAt H p).open_target.preimage I.continuous_symm).interior_eq]
    exact ⟨(hball htr).1.2, hti⟩
  let R : E × ℝ → M := fun q => (extChartAt I p).symm (F q)
  have hR : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ R V := by
    intro q hq
    have hfq := hF.contMDiffAt (hDopen.mem_nhds hq.1)
    have hcq : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (F q) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hq.2.2)
    exact (hcq.comp q hfq).contMDiffWithinAt
  have henter : ∀ q ∈ V, I.IsInteriorPoint (R q) := by
    intro q hq
    exact DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source I ∞
      (by simp) ((DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target hq.2.2)
  have hgeo : ∀ q ∈ V, HasGeodesicEquationAt g (fun t => R (q.1, t)) q.2 := by
    intro q hq
    have hfq := hF.contMDiffAt (hDopen.mem_nhds hq.1)
    have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
        (boundaryPoleFlowFamily G y q.1) q.2 :=
      hfq.comp (f := fun t : ℝ => (q.1, t)) q.2
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
      G y q.1
    have hnative := (hi.isGeodesicAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds hq.1)).hasGeodesicEquationAt
    exact boundaryChart_geodesicEquation g p G O hG
      (boundaryPoleFlowFamily G y q.1) q.2 hq.2 hslice hnative
  have hcanonical : ∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
      modelBoundary.inwardCoordE =
        fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE :=
    ⟨0, 1, zero_lt_one, by simp⟩
  obtain ⟨ε, hε, hcenter⟩ := hbirth modelBoundary.inwardCoordE hcanonical
  have hmid : ε / 2 ∈ Ioo 0 ε := by constructor <;> linarith
  obtain ⟨ρ, _σ, hval, hρ, _hσ, _hseed⟩ :=
    boundary_original_phase_seed V R hR henter modelBoundary.inwardCoordE (ε / 2)
      (hcenter (ε / 2) hmid)
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, ?_, hbirth⟩
  intro q hq
  refine ⟨hq.1, hq.2, hval q hq, ?_⟩
  have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun t => ρ (q.1, t)) q.2 :=
    (hρ.contMDiffAt (V.isOpen.mem_nhds hq)).comp
      (f := fun t : ℝ => (q.1, t)) q.2
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hnear : ∀ᶠ t in 𝓝 q.2, (q.1, t) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
  have hev : (fun t => ((ρ (q.1, t) : U) : M)) =ᶠ[𝓝 q.2]
      (fun t => R (q.1, t)) := by
    filter_upwards [hnear] with t ht
    exact hval (q.1, t) ht
  have horig := HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hev.eq_of_nhds hev (hgeo q hq)
  exact (boundaryInteriorAtlas_geodesicEquation_iff g (fun t => ρ (q.1, t)) q.2 hslice).mpr
    horig

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section BoundaryRayInitialAlive

set_option autoImplicit false

noncomputable section

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientComplete : CompleteSpace E] [ambientDimension : NeZero (Module.finrank ℝ E)]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

omit ambientComplete in
theorem boundaryCompleteFlow_radial_small
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete G)
    (y v : E) (hunit : G.inner y v v = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ {t : ℝ}, 0 ≤ t → t < r →
      riemannianEDistOf G y (boundaryPoleFlowFamily G y v t) = ENNReal.ofReal t := by
  let : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : T2Space E := inferInstance
  let : SigmaCompactSpace E := inferInstance
  let : TopologicalSpace.MetrizableSpace E :=
    Manifold.metrizableSpace (I := 𝓘(ℝ, E)) (M := E)
  let : T3Space E := inferInstance
  let : PseudoEMetricSpace E :=
    (DifferentialGeometry.inducedEMetricSpace (I := 𝓘(ℝ, E)) G).toPseudoEMetricSpace
  let : UniformSpace E := ‹PseudoEMetricSpace E›.toUniformSpace
  have hcompleteE : CompleteSpace E := hcomplete.complete
  let : CompleteSpace E := hcompleteE
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨by intro x z; rfl⟩
  let hEnorm : IsMetricNorm G := isMetricNorm_of_riemannianBundle (I := 𝓘(ℝ, E)) G
  obtain ⟨r, hr, hradial⟩ := radial_riemannianEDist_eq_of_small
    (I := 𝓘(ℝ, E)) G hEnorm y
  refine ⟨r, hr, ?_⟩
  intro t ht htr
  have hflow : boundaryPoleFlowFamily G y v t =
      expMapIntrinsic G hEnorm y (t • (v : TangentSpace 𝓘(ℝ, E) y)) := by
    unfold boundaryPoleFlowFamily
    let vT : TangentSpace 𝓘(ℝ, E) y := v
    calc
      (G.geodesicFlow (⟨y, vT⟩ : TangentBundle 𝓘(ℝ, E) E) t).proj =
          intrinsicGeodesic G hEnorm y vT t :=
        Bundle.ContMDiffRiemannianMetric.proj_geodesicFlow_eq_intrinsicGeodesic
          G hEnorm y vT t
      _ = intrinsicGeodesic G hEnorm y (t • vT) 1 := by
        rw [← intrinsicGeodesic_smul (I := 𝓘(ℝ, E)) G hEnorm y vT t]
      _ = expMapIntrinsic G hEnorm y (t • vT) := rfl
  calc
    riemannianEDistOf G y (boundaryPoleFlowFamily G y v t) =
        riemannianEDist (𝓘(ℝ, E)) y (boundaryPoleFlowFamily G y v t) :=
      riemannianEDistOf_eq_riemannianEDist (I := 𝓘(ℝ, E)) G hEnorm y _
    _ = riemannianEDist (𝓘(ℝ, E)) y
        (expMapIntrinsic G hEnorm y (t • (v : TangentSpace 𝓘(ℝ, E) y))) :=
      congrArg (riemannianEDist (𝓘(ℝ, E)) y) hflow
    _ = ENNReal.ofReal t := hradial hunit ht htr

omit ambientComplete ambientDimension modelBoundary in
theorem boundaryOriginal_chartRadial_lowerBound
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hpO : extChartAt I p p ∈ O)
    (hmetric : ∀ y ∈ (O : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart g p y v w)
    (γ : ℝ → M) (F : ℝ → E)
    (rBirth : ℝ) (hrBirth : 0 < rBirth)
    (hcoord : ∀ t, 0 < t → t < rBirth → extChartAt I p (γ t) = F t)
    (hupper : ∀ t, 0 < t → t < rBirth →
      riemannianEDistOf g p (γ t) ≤ ENNReal.ofReal t)
    (rRadial : ℝ) (hrRadial : 0 < rRadial)
    (hradial : ∀ t, 0 ≤ t → t < rRadial →
      riemannianEDistOf G (extChartAt I p p) (F t) = ENNReal.ofReal t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rBirth ∧ ∀ t, 0 < t → t < r →
      riemannianEDistOf g p (γ t) = ENNReal.ofReal t := by
  obtain ⟨rChart, hrChart, hchart⟩ := exists_boundaryChart_edist_le g G p O hpO hmetric
  let r := min rChart rRadial
  let r' := min rBirth r
  have hr : 0 < r' := lt_min hrBirth (lt_min hrChart hrRadial)
  refine ⟨r', hr, min_le_left _ _, ?_⟩
  intro t ht htR
  have htBirth : t < rBirth := lt_of_lt_of_le htR (min_le_left _ _)
  have htRadialOuter : t < r := lt_of_lt_of_le htR (min_le_right _ _)
  have htChart : t < rChart := lt_of_lt_of_le htRadialOuter (min_le_left _ _)
  have htRadial : t < rRadial := lt_of_lt_of_le htRadialOuter (min_le_right _ _)
  have hball : γ t ∈ riemannianClosedBallOf g p rChart := by
    change riemannianEDistOf g p (γ t) ≤ ENNReal.ofReal rChart
    exact (hupper t ht htBirth).trans (ENNReal.ofReal_le_ofReal (le_of_lt htChart))
  have hpball : p ∈ riemannianClosedBallOf g p rChart := by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal rChart
    rw [riemannianEDistOf_self]
    exact (ENNReal.ofReal_pos.mpr hrChart).le
  have hchartLower := hchart p hpball (γ t) hball
  rw [hcoord t ht htBirth] at hchartLower
  have hGdist := hradial t ht.le htRadial
  exact le_antisymm (hupper t ht htBirth) (hGdist.symm.le.trans hchartLower)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end

end BoundaryRayInitialAlive
