module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeGrowth
public import DifferentialGeometry.Analysis.Calculus.UniformInversePowerBounds
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false
noncomputable section

section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Measure MeasureTheory DifferentialGeometry.Topology.ThreeManifold
open scoped Bundle ENNReal

namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[instance_reducible] private noncomputable def carrierPseudoEMetric (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) : PseudoEMetricSpace W.Carrier :=
  letI : Bundle.RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) :=
    ⟨g.toRiemannianMetric⟩
  letI : (x : W.Carrier) → InnerProductSpace ℝ (TangentSpace W.model x) := fun x =>
    InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : W.Carrier => TangentSpace W.model x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  PseudoEMetricSpace.ofRiemannianMetric W.model W.Carrier

theorem exists_radius_bound_of_volume_lower (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (w : ℝ) (hw : 0 < w) :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : W.Carrier) (r : ℝ), 0 < r →
      ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r → r ≤ R := by
  let : MeasurableSpace W.Carrier := borel W.Carrier
  have : BorelSpace W.Carrier := ⟨rfl⟩
  let μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure W.model W.Carrier g
  have : IsFiniteMeasure μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let hPseudo : PseudoEMetricSpace W.Carrier := carrierPseudoEMetric W g
  have hball (p : W.Carrier) (r : ℝ) : ballVolume g p r =
      μ (Metric.eball p (ENNReal.ofReal r)) := by
    change μ (riemannianBallOf g p r) = μ (Metric.eball p (ENNReal.ofReal r))
    congr 1
    ext y
    rw [riemannianBallOf, Metric.mem_eball, edist_comm]
    rfl
  obtain ⟨R, hR, hbound⟩ := MeasureTheory.exists_radius_bound_of_volume_lower μ hw
  refine ⟨R, hR, ?_⟩
  intro p r hr hvol
  exact hbound p r hr (by simpa only [hball p r] using hvol)

end DifferentialGeometry.Geometry.Collapse
end

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem exists_common_curvature_derivative_bound_for_families (K : ℕ)
    (ι : ℕ → Type*)
    (W : (j : ℕ) → ι j → CompactCarrier.{u})
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (R : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (hR : ∀ j w, 0 < R j w) (hB : ∀ j, 0 ≤ B j)
    (radius_bound : ∀ j (i : ι j) (p : (W j i).Carrier) (w r : ℝ), 0 < w →
      w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < r →
      ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r → r ≤ R j w)
    (derivative_bound : ∀ j (i : ι j) (k : ℕ), k ≤ K → ∀ p : (W j i).Carrier,
      curvatureDerivativeNorm (g j i) k p ≤ B j)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ,
      (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (i : ι j) (w₀ : ℝ), 0 < w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g j i) K A w₀ := by
  classical
  let X : ℕ → Type _ := fun j => Σ i : ι j, (W j i).Carrier × (W j i).Carrier
  let f : (j : ℕ) → (k : ℕ) → X j → ℝ := fun j k x =>
    curvatureDerivativeNorm (g j x.1) k x.2.2
  let P : (j : ℕ) → X j → ℝ → ℝ → Prop := fun j x w r =>
    0 < R j w ∧ w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j x.1) x.2.1 ∧
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j x.1) x.2.1 r ∧
      x.2.2 ∈ riemannianBallOf (g j x.1) x.2.1 r
  have hf : ∀ j k, k ≤ K → ∀ x : X j, f j k x ≤ B j := by
    intro j k hk x
    exact derivative_bound j x.1 k hk x.2.2
  have heventual : ∀ w, 0 < w → ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ j, N ≤ j → ∀ k, k ≤ K → ∀ (x : X j) (r : ℝ), 0 < r → r ≤ R j w →
        P j x w r → f j k x ≤ C * (r ^ (k + 2))⁻¹ := by
    intro w hw
    by_cases hwc : w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
    · obtain ⟨N, C, hC, h⟩ := eventual_bound w hw hwc
      refine ⟨N, C, hC, ?_⟩
      intro j hj k hk x r hr _ hP
      exact h j hj x.1 x.2.1 r hr hP.2.2.1 hP.2.2.2.1 k hk x.2.2 hP.2.2.2.2
    · refine ⟨0, 1, by norm_num, ?_⟩
      intro j _ k hk x r hr hrR hP
      exact (hwc hP.2.1).elim
  obtain ⟨A, hApos, hA⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_inverse_power_bound_of_eventual_on
      K X f R B P hB hf heventual
  refine ⟨A, hApos, ?_⟩
  intro j i w₀ hw₀ p w r hw₀w hwc hr hcurv hvol k hk q hq
  have hw : 0 < w := lt_of_lt_of_le hw₀ hw₀w
  have hrR : r ≤ R j w := radius_bound j i p w r hw hwc hr hcurv hvol
  exact hA w hw j k hk ⟨i, p, q⟩ r hr hrR ⟨hR j w, hwc, hcurv, hvol, hq⟩

theorem exists_common_curvature_derivative_bound_of_volume_tests (K : ℕ)
    (W : ℕ → CompactCarrier.{u})
    (g : (j : ℕ) → SmoothRiemannianMetric (W j).model (W j).Carrier)
    (R : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (hR : ∀ j w, 0 < R j w) (hB : ∀ j, 0 ≤ B j)
    (radius_bound : ∀ j (p : (W j).Carrier) (w r : ℝ), 0 < w →
      w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < r →
      ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j) p →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j) p r → r ≤ R j w)
    (derivative_bound : ∀ j (k : ℕ), k ≤ K → ∀ p : (W j).Carrier,
      curvatureDerivativeNorm (g j) k p ≤ B j)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (p : (W j).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j) p r,
            curvatureDerivativeNorm (g j) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ,
      (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (w₀ : ℝ), 0 < w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g j) K A w₀ := by
  exact exists_common_curvature_derivative_bound_for_families K (fun _ => Unit)
    (fun j _ => W j) (fun j _ => g j) R B hR hB
    (fun j _ => radius_bound j) (fun j _ => derivative_bound j)
    (fun w hw hc => by
      obtain ⟨N, C, hC, h⟩ := eventual_bound w hw hc
      exact ⟨N, C, hC, fun j hj _ => h j hj⟩) |>.imp fun A h =>
        ⟨h.1, fun j => h.2 j ()⟩

theorem exists_common_curvature_derivative_bound (K : ℕ)
    (W : ℕ → CompactCarrier.{u})
    (g : (j : ℕ) → SmoothRiemannianMetric (W j).model (W j).Carrier)
    (R B : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hB : ∀ j, 0 ≤ B j)
    (radius_bound : ∀ j (p : (W j).Carrier) (r : ℝ), 0 < r →
      ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j) p → r ≤ R j)
    (derivative_bound : ∀ j (k : ℕ), k ≤ K → ∀ p : (W j).Carrier,
      curvatureDerivativeNorm (g j) k p ≤ B j)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (p : (W j).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j) p r,
            curvatureDerivativeNorm (g j) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ,
      (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (w₀ : ℝ), 0 < w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g j) K A w₀ := by
  exact exists_common_curvature_derivative_bound_of_volume_tests K W g (fun j _ => R j) B
    (fun j _ => hR j) hB (fun j p _ r _ _ hr hρ _ => radius_bound j p r hr hρ)
    derivative_bound eventual_bound

theorem exists_common_curvature_derivative_bound_of_eventual (K : ℕ)
    (ι : ℕ → Type*) [∀ j, Finite (ι j)]
    (W : (j : ℕ) → ι j → CompactCarrier.{u})
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ,
      (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (i : ι j) (w₀ : ℝ), 0 < w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g j i) K A w₀ := by
  classical
  let _ (j : ℕ) : Fintype (ι j) := Fintype.ofFinite (ι j)
  choose b hbpos hb using fun j i => exists_bound_curvatureDerivativeNorm_of_compactSpace (g j i) K
  choose! R _hRpos hR using fun j i w hw => exists_radius_bound_of_volume_lower (W j i) (g j i) w hw
  let B : ℕ → ℝ := fun j => ∑ i : ι j, b j i
  let L : ℕ → ℝ → ℝ := fun j w => 1 + ∑ i : ι j, max 1 (R j i w)
  have hL : ∀ j w, 0 < L j w := by
    intro j w
    have : 0 ≤ ∑ i : ι j, max 1 (R j i w) :=
      Finset.sum_nonneg fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    dsimp [L]
    linarith
  have hB : ∀ j, 0 ≤ B j := fun j => Finset.sum_nonneg fun i _ => hbpos j i
  apply exists_common_curvature_derivative_bound_for_families K ι W g L B hL hB
  · intro j i p w r hw _ hr _ hv
    have hsum : max 1 (R j i w) ≤ ∑ i : ι j, max 1 (R j i w) :=
      Finset.single_le_sum (fun l _ => (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left 1 (R j l w)))
        (Finset.mem_univ i)
    have hrR := hR j i w hw p r hr hv
    have := le_max_right 1 (R j i w)
    dsimp [L]
    linarith
  · intro j i k hk p
    exact (hb j i k hk p).trans (Finset.single_le_sum (fun l _ => hbpos j l) (Finset.mem_univ i))
  · exact eventual_bound

end DifferentialGeometry.Geometry.Collapse
