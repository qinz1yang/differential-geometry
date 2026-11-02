import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveCover
import DifferentialGeometry.Topology.Covering.FiniteFundamentalGroup
import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.ThreeManifold.Closed
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import DifferentialGeometry.Topology.Covering.Fiber.Equivalence

noncomputable section
open Metric Manifold MeasureTheory Set
open scoped ContDiff RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology

section ThreeDimensional

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SigmaCompactSpace M]

theorem exists_spherical_cover_of_admits_constant_positive_sectional_curvature
    (hM : isClosedThreeManifold (I := 𝓡 3) (M := M))
    (hconst : admitsConstantPositiveSectionalCurvature (I := 𝓡 3) (M := M)) :
    (∃ p : SphereThree → M, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) ∧
      ∀ x : M, Finite (FundamentalGroup M x) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : Inhabited M := Classical.inhabited_of_nonempty inferInstance
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := 𝓡 3) (M := M)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨by norm_num⟩
  obtain ⟨g, c, hc, hsec⟩ := hconst
  obtain ⟨d, _⟩ := sphereCover_one (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
    (by norm_num) g c hc hsec (sphereBasisPt 0) (sphereBasisPt 1)
    (sphereBasisPt_ne (by decide)) (sphereBasisPt_ne_neg (by decide))
  let p : SphereThree → M := Riemannian.Topology.UniversalCover.proj ∘ d
  have hp : IsCoveringMap p :=
    (Riemannian.Topology.UniversalCover.proj_isCoveringMap (X := M)).comp_homeomorph
      d.toHomeomorph
  have hproj : Function.Surjective
      (Riemannian.Topology.UniversalCover.proj : Riemannian.Topology.UniversalCover M → M) := by
    let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath default x)⟩, rfl⟩
  have hs : Function.Surjective p := hproj.comp d.surjective
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (Riemannian.Topology.UniversalCover.proj_localDiffeo (I := 𝓡 3) (M := M))
      d.isLocalDiffeomorph
  exact ⟨⟨p, hp, hs, hl⟩,
    finite_fundamentalGroup_of_compact_simplyConnected_cover p hp hs⟩

end ThreeDimensional

section GeneralDimension

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

noncomputable def roundSphereMetric (n : ℕ) (k : ℝ) (hk : 0 < k) :
    SmoothRiemannianMetric (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  scaleMetric k⁻¹ (inv_pos.mpr hk)
    (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))

private theorem sphereSimplyConnectedSpace (n : ℕ) (hn : 1 < n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by simp [v]
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  refine simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one v hv ?_
  have hfin : Module.finrank ℝ ((ℝ ∙ v)ᗮ) = n :=
    Submodule.finrank_orthogonal_span_singleton hv0
  rw [← Module.finrank_eq_rank', hfin]
  exact_mod_cast hn

theorem exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
    [CompactSpace M] [ConnectedSpace M] (hn : 1 < n)
    (g : SmoothRiemannianMetric (𝓡 n) M) {k : ℝ} (hk : 0 < k)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      metricRm04StandardAt (I := 𝓡 n) (M := M) g x v w w v =
        k * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w))
    (x₀ : M) :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M)
      (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p),
      Function.Surjective p ∧ IsCoveringMap p ∧
      localPullMetric g p hp = roundSphereMetric n k hk ∧
      (∀ x : M, {y | p y = x}.encard = (Nat.card (FundamentalGroup M x₀) : ℕ∞)) ∧
      Finite (FundamentalGroup M x₀) ∧ 0 < Nat.card (FundamentalGroup M x₀) ∧
      riemannianVolumeMeasure (𝓡 n) M g Set.univ =
        riemannianVolumeMeasure (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundSphereMetric n k hk) Set.univ / Nat.card (FundamentalGroup M x₀) := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let _ : Nonempty M := ⟨x₀⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : SimplyConnectedSpace S := sphereSimplyConnectedSpace n hn
  obtain ⟨p, hsl, hsurj, hcover, hmetric⟩ :=
    exists_round_sphere_cover_of_constant_positive_sectional_curvature
      (I := 𝓡 n) (M := M) hn inferInstance inferInstance inferInstance (by simp) g k hk hsec
  have hpull : localPullMetric g p hsl = roundSphereMetric n k hk := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    have hm := hmetric z v w
    rw [scaleMetric_inner] at hm
    rw [roundSphereMetric, scaleMetric_inner, localPullMetric_inner]
    rw [← hm]
    field_simp
  have hcard : ∀ x : M, {y | p y = x}.encard = (Nat.card (FundamentalGroup M x₀) : ℕ∞) := by
    intro z
    let : Finite (p ⁻¹' {z}) :=
      Riemannian.Topology.UniversalCover.isCoveringMap_fibre_finite_of_compact hcover z
    obtain ⟨y, hy⟩ := hsurj z
    have hc : (p ⁻¹' {z}).ncard = Nat.card (FundamentalGroup M z) :=
      Nat.card_congr (Riemannian.Topology.UniversalCover.fibreEquivFundamentalGroup
        hcover z (⟨y, hy⟩ : p ⁻¹' {z}))
    have he := Nat.card_congr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z x₀).toEquiv
    have hfin : (p ⁻¹' {z}).Finite := Set.toFinite _
    have hf := hfin.cast_ncard_eq.symm
    rw [hc, he] at hf
    exact hf
  have hfinite : Finite (FundamentalGroup M x₀) :=
    DifferentialGeometry.Topology.finite_fundamentalGroup_of_compact_simplyConnected_cover
      p hcover hsurj x₀
  let _ : Finite (FundamentalGroup M x₀) := hfinite
  let _ : Nonempty (FundamentalGroup M x₀) := ⟨1⟩
  have hpos : 0 < Nat.card (FundamentalGroup M x₀) := Nat.card_pos
  have hvol : riemannianVolumeMeasure (𝓡 n) M g Set.univ =
      riemannianVolumeMeasure (𝓡 n) S (roundSphereMetric n k hk) Set.univ /
        Nat.card (FundamentalGroup M x₀) := by
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hm := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
      (I := 𝓡 n) (M := S) (N := M) (roundSphereMetric n k hk) g hsl hpull
      (Nat.card (FundamentalGroup M x₀)) hcard
    have htotal := congrArg (fun μ : Measure M => μ Set.univ) hm
    rw [Measure.map_apply hsl.contMDiff.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.smul_apply, smul_eq_mul] at htotal
    rw [ENNReal.eq_div_iff (by exact_mod_cast Nat.ne_of_gt hpos) (ENNReal.natCast_ne_top _)]
    exact htotal.symm
  exact ⟨p, hsl, hsurj, hcover, hpull, hcard, hfinite, hpos, hvol⟩

theorem finite_fundamentalGroup_and_volume_eq_of_constant_positive_curvature
    [CompactSpace M] [ConnectedSpace M] (hn : 1 < n)
    (g : SmoothRiemannianMetric (𝓡 n) M) {k : ℝ} (hk : 0 < k)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      metricRm04StandardAt (I := 𝓡 n) (M := M) g x v w w v =
        k * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w))
    (x₀ : M) :
    Finite (FundamentalGroup M x₀) ∧ 0 < Nat.card (FundamentalGroup M x₀) ∧
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M, IsCoveringMap p ∧
      riemannianVolumeMeasure (𝓡 n) M g Set.univ =
        riemannianVolumeMeasure (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundSphereMetric n k hk) Set.univ / Nat.card (FundamentalGroup M x₀) := by
  obtain ⟨p, _hp, _hsurj, hcover, _hpull, _hcard, hfinite, hpos, hvol⟩ :=
    exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
      hn g hk hsec x₀
  exact ⟨hfinite, hpos, p, hcover, hvol⟩

end GeneralDimension

end DifferentialGeometry.Geometry
