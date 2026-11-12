module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci
public import DifferentialGeometry.Geometry.Curvature.Convergence.Sectional
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Local
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedSectionalLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedSectionalLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedSectionalLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedSectionalLimitOne : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
local instance pointedSectionalLimitT2 : T2Space L.M := L.t2
local instance pointedSectionalLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedSectionalApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedSectionalApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedSectionalApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedSectionalApproxOne (k : ℕ) :
    IsManifold I 1 (X.obj k).M :=
  IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
local instance pointedSectionalApproxT2 (k : ℕ) :
    T2Space (X.obj k).M := (X.obj k).t2
local instance pointedSectionalApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedSectionalSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Φ k) := metricSourceDomainTopology Φ k
local instance pointedSectionalSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Φ k) := metricSourceDomainChartedSpace Φ k
local instance pointedSectionalSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := metric_source_domain_smooth Φ k
local instance pointedSectionalSourceOne (k : ℕ) :
    IsManifold I 1 (MetricSourceDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricSourceDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedSectionalSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Φ k) := metric_source_domain_t2 Φ k
local instance pointedSectionalSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
  metric_source_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Φ k)

local instance pointedSectionalTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Φ k) := metricTargetDomainTopology Φ k
local instance pointedSectionalTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Φ k) := metricTargetDomainChartedSpace Φ k
local instance pointedSectionalTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) := metric_target_domain_smooth Φ k
local instance pointedSectionalTargetOne (k : ℕ) :
    IsManifold I 1 (MetricTargetDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricTargetDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedSectionalTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Φ k) := metric_target_domain_t2 Φ k
local instance pointedSectionalTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
  metric_target_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Φ k)

variable {Φ}

omit [NeZero (Module.finrank ℝ E)] in
theorem ricci_nonnegative_of_pointed_canonical_convergence
    (hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Φ (CanonicalMetricCompactness.canonicalSourceData Φ) K 2)
    (hsec : ∀ᶠ k in atTop, ∀ y : L.M, y ∈ Φ.source k →
      metricRm04At (I := I) (X.obj (subseq k)).metric (Φ.map k y) ∈
        tensor04SectionalNonnegativeCone (I := I)) :
    ∀ x : L.M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (I := I) L.metric x v v := by
  intro x v
  exact Geometry.Riemannian.BonnetMyers.ricci_nonneg_of_sec L.metric x
    (DifferentialGeometry.Geometry.Curvature.sectional_nonnegative_of_pointed_canonical_convergence hconv hsec x) v

omit [NeZero (Module.finrank ℝ E)] in
theorem sectional_nonnegative_in_canonicalMetricCompactness
    (C : CanonicalMetricCompactness (I := I) X)
    (hsec : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      let _ : ChartedSpace H (X.obj k).M := (X.obj k).charted
      let _ : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      let _ : T2Space (X.obj k).M := (X.obj k).t2
      let _ : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      ∀ y : (X.obj k).M, metricRm04At (I := I) (X.obj k).metric y ∈
        tensor04SectionalNonnegativeCone (I := I)) :
    let P := C.compactness.limit
    let _ : TopologicalSpace P.M := P.topology
    let _ : ChartedSpace H P.M := P.charted
    let _ : IsManifold I ∞ P.M := P.smooth
    let _ : T2Space P.M := P.t2
    let _ : SigmaCompactSpace P.M := P.sigmaCompact
    ∀ x : P.M, metricRm04At (I := I) P.metric x ∈
      tensor04SectionalNonnegativeCone (I := I) := by
  let P := C.compactness.limit
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : T2Space P.M := P.t2
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  have hD : C.compactness.convergence.metrics.domain =
      CanonicalMetricCompactness.canonicalSourceData C.compactness.maps :=
    funext C.domain_eq_canonical
  have hc : ∀ K : Set P.M, IsCompact K →
      metricSourceConvergesOn (I := I) C.compactness.maps
        (CanonicalMetricCompactness.canonicalSourceData C.compactness.maps) K 2 := by
    intro K hK
    have ht := C.compactness.convergence.metrics.converges K hK 2
    rw [hD] at ht
    exact ht
  apply DifferentialGeometry.Geometry.Curvature.sectional_nonnegative_of_pointed_canonical_convergence hc
  exact Filter.Eventually.of_forall
    (fun k y _hy => hsec (C.compactness.subseq k) (C.compactness.maps.map k y))

theorem sectional_nonnegative_in_metricCompactness
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hsec : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      let _ : ChartedSpace H (X.obj k).M := (X.obj k).charted
      let _ : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      let _ : T2Space (X.obj k).M := (X.obj k).t2
      let _ : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      ∀ y : (X.obj k).M, metricRm04At (I := I) (X.obj k).metric y ∈
        tensor04SectionalNonnegativeCone (I := I)) :
    let C := inp.metricCompactness hcomplete hconn
    let _ : TopologicalSpace C.limit.M := C.limit.topology
    let _ : ChartedSpace H C.limit.M := C.limit.charted
    let _ : IsManifold I ∞ C.limit.M := C.limit.smooth
    let _ : T2Space C.limit.M := C.limit.t2
    let _ : SigmaCompactSpace C.limit.M := C.limit.sigmaCompact
    ∀ x : C.limit.M, metricRm04At (I := I) C.limit.metric x ∈
      tensor04SectionalNonnegativeCone (I := I) :=
  sectional_nonnegative_in_canonicalMetricCompactness
    (inp.canonicalMetricCompactness hcomplete hconn) hsec

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
