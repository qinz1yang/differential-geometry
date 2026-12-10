module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.DiscCoreSurfaceTypes
public import DifferentialGeometry.Geometry.Collapse.SimultaneousProductionBindings

public section

set_option autoImplicit false

noncomputable section

section MoveDiscCoreSurfaceSoulTypes

open Bundle Set Function Module Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.VectorBundle

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem discCore_surface_soul_types_of_unit_map_dichotomy
    (e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞)
    (hd : Module.finrank ℝ (E2 × F) = 2 + 1)
    (hQ : (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
        (∀ x, ‖(ν x).2‖ = 1) ∧ Function.Injective ν ∧
        (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
        (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) ∨
      (∃ ν : T2 → TotalSpace F V, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
        (∀ p, ‖(ν p).2‖ = 1) ∧ Function.Injective ν ∧
        (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) ∧
        (∀ x y : AddCircle (1 : ℝ),
          ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) ∧
        IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj)))
    (T : ℝ) (hT : 0 < T) :
    letI := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
    (∃ (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : {x : N // ‖(e.symm x).2‖ ≤ T} → projectiveThreeSpaceLift.{u}.Carrier),
      IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
      range f = {y | y ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1} ∧
      ∀ x, f x ∈ c.chart '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
        ‖(e.symm x.val).2‖ = T) ∨
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {x : N // ‖(e.symm x).2‖ ≤ T} DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{u} ∞,
      ∀ x, ‖(e.symm x.val).2‖ = T ↔ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction (Φ x).val = 0 := by
  let := DifferentialGeometry.Topology.VectorBundle.discCoreChartedSpace e hd T hT
  rcases hQ with ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩ | ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩
  · exact Or.inl (exists_puncturedRP3_embedding_discCore_of_antipodal_unit_map.{u} e hd ν hν hνS
      hνinj hνsurj hνneg hνloc T hT)
  · exact Or.inr (exists_mobiusBundleSet_diffeomorph_discCore_of_klein_unit_map.{u} e hd ν hν hνS
      hνinj hνsurj hνneg hνloc T hT)

end DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.VectorBundle

end MoveDiscCoreSurfaceSoulTypes

section MoveNormalizedSequence

open Set Metric Filter Real Bundle Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem normalizedCenterMetric_eq_scaleMetric {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) {r : ℝ} (hr : 0 < r) :
    normalizedCenterMetric g r hr = scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g := by
  unfold normalizedCenterMetric
  congr 1
  rw [inv_pow]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem riemannianEDistOf_normalizedCenterMetric {M : Type*} [m : MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {r : ℝ} (hr : 0 < r)
    (a b : M) :
    riemannianEDistOf (normalizedCenterMetric g r hr) a b =
      ENNReal.ofReal (@dist M (m.rescale r⁻¹ (inv_pos.mpr hr)).toDist a b) := by
  rw [normalizedCenterMetric_eq_scaleMetric]
  exact DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale g hmetric hr a b

theorem normalized_sequence_hypotheses (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (z : ∀ j, X (a j)) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hrz : ∀ j, r j ≤ 2 * Volume.firstVolumeScale (g (a j)) (z j) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) :
    (∀ j a' b', riemannianEDistOf (normalizedCenterMetric (g (a j)) (r j) (hr j)) a' b' =
      ENNReal.ofReal (@dist (X (a j)) ((mX (a j)).rescale (r j)⁻¹ (inv_pos.mpr (hr j))).toDist
        a' b')) ∧
    0 < (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) ∧
    (∀ᶠ j in atTop, ENNReal.ofReal ((w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) /
        (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2)) ≤
      riemannianVolumeMeasure I (X (a j)) (normalizedCenterMetric (g (a j)) (r j) (hr j))
        (riemannianBallOf (normalizedCenterMetric (g (a j)) (r j) (hr j)) (z j) 1)) ∧
    (∀ R > 0, ∀ᶠ j in atTop, ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g (a j)) (r j) (hr j)) (z j) R,
        curvDerivNorm k (normalizedCenterMetric (g (a j)) (r j) (hr j)) y ≤
          (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
    Tendsto (fun j => ((α (a j) / 4) ^ 2)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun j => α (a j) / 4) atTop atTop ∧
    (∀ᶠ j in atTop, ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g (a j)) (r j) (hr j))
        (z j) (α (a j) / 4),
      SectionalBoundedBelowAt (normalizedCenterMetric (g (a j)) (r j) (hr j)) y
        (-((α (a j) / 4) ^ 2)⁻¹)) := by
  have hdata := ha.eventually
    (eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder hΛ hw hwc)
  have hαa : Tendsto (fun j => α (a j)) atTop atTop := hα.comp ha
  have hH : Tendsto (fun j => α (a j) / 4) atTop atTop :=
    hαa.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hHinv : Tendsto (fun j => ((α (a j) / 4) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp hH)
  have hv0 : 0 < (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) / (24 * ∫ t in (0 : ℝ)..1, sinh t ^ 2) := by
    obtain ⟨j, hj⟩ := hdata.exists
    exact (hj.2.2.2 (z j) (r j) (hr j) (hrz j)).1
  refine ⟨fun j => riemannianEDistOf_normalizedCenterMetric (g (a j)) (hmetric (a j)) (hr j),
    hv0, ?_, fun R hR => ?_, hHinv, hH, ?_⟩
  · filter_upwards [hdata] with j hj
    have h := (hj.2.2.2 (z j) (r j) (hr j) (hrz j)).2.1
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    exact ENNReal.ofReal_toReal_le
  · filter_upwards [hdata, hαa.eventually_gt_atTop (2 * R + 2)] with j hj hjα k hk y hy
    rw [← curvatureDerivativeNorm_eq_curvDerivNorm]
    exact (hj.2.2.2 (z j) (r j) (hr j) (hrz j)).2.2.2 R hR hjα k hk y hy
  · filter_upwards [hdata] with j hj y hy
    exact (hj.2.2.2 (z j) (r j) (hr j) (hrz j)).2.2.1 y hy

end DifferentialGeometry.Geometry.Collapse

end MoveNormalizedSequence

end
