module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci
public import DifferentialGeometry.Geometry.Curvature.Convergence.Sectional
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Local
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle _root_.Manifold Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq)

attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitOne
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalLimitSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxOne
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalApproxSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceOne
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalSourceSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetOne
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedSectionalTargetSigma

variable {Φ}

omit [NeZero (Module.finrank ℝ E)] in
theorem ricci_nonnegative_of_pointed_canonical_convergence
    (hconv : ∀ K : Set L.M, IsCompact K →
      Convergence.metricSourceConvergesOn (I := I) Φ (CanonicalMetricCompactness.canonicalSourceData Φ) K 2)
    (hsec : ∀ᶠ k in atTop, ∀ y : L.M, y ∈ Φ.source k →
      metricRm04At (I := I) (X.obj (subseq k)).metric (Φ.map k y) ∈
        tensor04SectionalNonnegativeCone (I := I)) :
    ∀ x : L.M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (I := I) L.metric x v v := by
  intro x v
  exact DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec L.metric x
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
      Convergence.metricSourceConvergesOn (I := I) C.compactness.maps
        (CanonicalMetricCompactness.canonicalSourceData C.compactness.maps) K 2 := by
    intro K hK
    have ht := C.compactness.convergence.metrics.converges K hK 2
    rw [hD] at ht
    exact ht
  apply DifferentialGeometry.Geometry.Curvature.sectional_nonnegative_of_pointed_canonical_convergence hc
  exact Filter.Eventually.of_forall
    (fun k y _hy => hsec (C.compactness.subseq k) (C.compactness.maps.map k y))

theorem sectional_nonnegative_in_metricCompactness
    (inp : Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactnessAssumptions (I := I) X)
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

end DifferentialGeometry.Geometry.Curvature

end
