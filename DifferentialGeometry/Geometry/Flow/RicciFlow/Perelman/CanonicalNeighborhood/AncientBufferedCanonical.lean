module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointNeckArmReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckDiameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNonroundBufferedLimit

public section

section AncientExtensionBufferedCanonical

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Background

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem isEmpty_strongNeck_of_inv_eleven_le {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ}
    (h : 1 / 11 ≤ eps) : IsEmpty (StrongNeck S D eps x t) :=
  ⟨fun neck => absurd neck.eps_small (not_lt.mpr h)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem isEmpty_strongNeck_two_mul_of_inv_twentytwo_le {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {alpha : ℝ} {x : M} {t : ℝ}
    (h : 1 / 22 ≤ alpha) : IsEmpty (StrongNeck S D (2 * alpha) x t) :=
  isEmpty_strongNeck_of_inv_eleven_le (by linarith)

theorem localCap_tube_metricDistance_lt_two_mul_radiusUpper {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : CanonicalWitness S D eps C1 C2 x t) (cap : LocalCap S D eps x t W.domain.carrier)
    {v : M} (hv : v ∈ cap.tube) :
    DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x v < 2 * (C1 / Real.sqrt (S.scalar t x)) := by
  have hQ : 0 < S.scalar t x := W.Q_pos
  have hrpos : 0 < W.radius :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hQ)) W.radius_lower
  have htube : cap.tube ⊆ W.domain.carrier :=
    fun _ hy => cap.union_eq.symm ▸ (Or.inr hy)
  have hball : riemannianEDistOf (S.metric t) x v < ENNReal.ofReal (2 * W.radius) :=
    W.inside_ball (htube hv)
  have hfinite : riemannianEDistOf (S.metric t) x v ≠ ⊤ :=
    ne_top_of_lt hball
  have hreal : (riemannianEDistOf (S.metric t) x v).toReal < 2 * W.radius := by
    rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * W.radius)]
    exact (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mpr hball
  have hupper : 2 * W.radius ≤ 2 * (C1 / Real.sqrt (S.scalar t x)) :=
    mul_le_mul_of_nonneg_left W.radius_upper (by norm_num)
  exact hreal.trans_le hupper

theorem localCap_tube_depth_lt_two_mul_comparisonConstant {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : CanonicalWitness S D eps C1 C2 x t) (cap : LocalCap S D eps x t W.domain.carrier)
    {H : ℝ} (hdepth : ∀ y ∈ cap.tube,
      H / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y)
    {v : M} (hv : v ∈ cap.tube) : H < 2 * C1 := by
  have hsqrt : 0 < Real.sqrt (S.scalar t x) := Real.sqrt_pos.mpr W.Q_pos
  have h1 : H / Real.sqrt (S.scalar t x) < 2 * (C1 / Real.sqrt (S.scalar t x)) :=
    (hdepth v hv).trans_lt (localCap_tube_metricDistance_lt_two_mul_radiusUpper W cap hv)
  rw [← mul_div_assoc] at h1
  rw [div_lt_div_iff_of_pos_right hsqrt] at h1
  linarith

theorem goodPointNeckArmFrontier_of_structure {kappa alpha theta epsStar Lmin Lmax : ℝ}
    (h : GoodPointNeckArmStructure.{u} kappa alpha theta epsStar Lmin Lmax) :
    ∃ C : ℝ, 0 < C ∧ GoodPointNeckArmFrontier.{u} kappa alpha theta C epsStar Lmin Lmax :=
  goodPointNeckArmFrontier_of_structure_and_coreDiameterBound h neckCoreDiameterBound_holds

theorem goodPointNeckArmFrontier_exists_iff_structure {kappa alpha theta epsStar Lmin Lmax : ℝ} :
    (∃ C : ℝ, 0 < C ∧ GoodPointNeckArmFrontier.{u} kappa alpha theta C epsStar Lmin Lmax) ↔
      GoodPointNeckArmStructure.{u} kappa alpha theta epsStar Lmin Lmax :=
  ⟨fun ⟨_C, _hC, hf⟩ => goodPointNeckArmStructure_of_frontier hf,
    fun h => goodPointNeckArmFrontier_of_structure h⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end AncientExtensionBufferedCanonical

section UniformNonroundWindowedBuffer

section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (D : Analysis.TimeInterval.RealTimeInterval) (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D)
        (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S D P.basepoint t),
        delta ≤ delta0 → Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular →
        (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
        ∃ B : BufferedCanonical P.S D alpha C H P.basepoint t,
          B.witness.capTubeHasNeckChart alpha := by
  classical
  by_contra hnone
  have hbad (n : ℕ) : ∃ (kappa : ℝ) (D : Analysis.TimeInterval.RealTimeInterval) (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D)
      (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S D P.basepoint t),
      delta ≤ 1 / ((n : ℝ) + 2) ∧ Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular ∧
      (¬ IsShrinkingSphericalSpaceFormFlow W.model) ∧ Nonempty (TangentOrientationSection W.model.M) ∧
      ¬ ∃ B : BufferedCanonical P.S D alpha ((n : ℝ) + 1) H P.basepoint t,
        B.witness.capTubeHasNeckChart alpha := by
    by_contra hn
    push Not at hn
    apply hnone
    refine ⟨(n : ℝ) + 1, 1 / ((n : ℝ) + 2), by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity, ?_, ?_⟩
    · apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro kappa D P delta t W hd hreg hnc o
      exact hn kappa D P delta t W hd hreg hnc ⟨o⟩
  choose kappa D P delta t W hdelta hregular hnotround horient hfail using hbad
  let W0 (i : ℕ) : WindowedModelWitness (delta i) universalKappaConstant (P i).S _ (P i).basepoint (t i) :=
    { W i with model_ancient := ((ancientKappaThree_universal_kappa_gap (W i).model (W i).model_ancient (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])).resolve_left (hnotround i)) }
  have hzero : Tendsto delta atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
    exact squeeze_zero (fun i => (W i).eps_pos.le) hdelta hbound
  let models := fun i => (W0 i).model
  obtain ⟨L, phi, hphi, Phi, hL, hLbase, _hKL, _hconv, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness models (fun i => (W0 i).model_ancient)
      (fun i => (W0 i).model_scalar_base)
  let F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W0 i).model.atTime 0⟩ (L.atTime 0) phi :=
    Phi.atTime (X := ancientPointedFlowSeq models) (L := L) 0
  have hcmp' : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W0 (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta) :=
    fun K hK A hA order eta heta => hcmp (-A) 0 (by linarith) le_rfl K hK order eta heta
  obtain ⟨C, _hC, hbuffer⟩ := exists_eventually_buffered_with_cap_neck_charts_of_nonround_oriented_windowed_models
    (fun i => (P i).isSolution) W0 hzero hregular L hphi.tendsto_atTop F hcmp' hL hLbase hnotround
    (fun i => Classical.choice (horient i)) ha hasmall H
  have hlarge : ∀ᶠ i in atTop, C < (phi i : ℝ) + 1 :=
    ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hphi.tendsto_atTop).eventually_gt_atTop C
  obtain ⟨i, hi, hCi⟩ := (hbuffer.and hlarge).exists
  obtain ⟨B, hB⟩ := hi
  apply hfail (phi i)
  refine ⟨B.enlargeConstants hCi, ?_⟩
  change (B.witness.enlargeConstants hCi.le hCi.le).capTubeHasNeckChart alpha
  exact hB.enlarge_constants hCi.le hCi.le

theorem exists_universal_nonround_windowed_buffer_constant
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (D : Analysis.TimeInterval.RealTimeInterval) (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D)
        (delta t : ℝ) (W : WindowedModelWitness delta kappa P.S D P.basepoint t),
        delta ≤ delta0 → Ioo (t - (delta * P.S.scalar t P.basepoint)⁻¹) t ⊆ D.regular →
        (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
        Nonempty (BufferedCanonical P.S D alpha C H P.basepoint t) := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ :=
    exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa D P delta t W hdelta hreg hnc orient
  obtain ⟨B, _⟩ := hmain kappa D P delta t W hdelta hreg hnc orient
  exact ⟨B⟩

theorem exists_universal_nonround_windowed_bufferedCanonical_with_cap_neck_charts
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ (delta : ℝ) (x : M) (t : ℝ)
          (W : WindowedModelWitness delta kappa S D x t),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          ∃ B : BufferedCanonical S D alpha C H x t, B.witness.capTubeHasNeckChart alpha := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ := exists_universal_nonround_windowed_buffer_constant_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta x t W hdelta hreg hnc orient
  let P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D := { M := M, basepoint := x, S := S, isSolution := hS }
  exact hmain kappa D P delta t W hdelta hreg hnc orient

theorem exists_universal_nonround_windowed_bufferedCanonical
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧ delta0 < 1 ∧
      ∀ (kappa : ℝ) (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ (delta : ℝ) (x : M) (t : ℝ)
          (W : WindowedModelWitness delta kappa S D x t),
          delta ≤ delta0 → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          Nonempty (BufferedCanonical S D alpha C H x t) := by
  obtain ⟨C, delta0, hC, hd, hd1, hmain⟩ :=
    exists_universal_nonround_windowed_bufferedCanonical_with_cap_neck_charts.{u} ha hasmall H
  refine ⟨C, delta0, hC, hd, hd1, ?_⟩
  intro kappa M _ _ _ _ _ D S hS delta x t W hdelta hreg hnc orient
  obtain ⟨B, _⟩ := hmain kappa M D S hS delta x t W hdelta hreg hnc orient
  exact ⟨B⟩

theorem exists_universal_nonround_windowed_canonicalWitness
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ,
      ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
          (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
          IsSolutionOn S D → ∀ (x : M) (t : ℝ) (W : WindowedModelWitness delta kappa S D x t),
          Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          (¬ IsShrinkingSphericalSpaceFormFlow W.model) → TangentOrientationSection W.model.M →
          Nonempty (CanonicalWitness S D eps C1 C2 x t) := by
  obtain ⟨C, delta, hC, hd, hd1, hmain⟩ := exists_universal_nonround_windowed_bufferedCanonical.{u} heps hsmall 1
  refine ⟨C, C, hC, hC, fun kappa => ⟨delta, hd, hd1, ?_⟩⟩
  intro M _ _ _ _ _ D S hS x t W hreg hnc orient
  obtain ⟨B⟩ := hmain kappa M D S hS delta x t W le_rfl hreg hnc orient
  exact ⟨B.canonicalWitnessMono B.tolerance_lt.le hsmall⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

end UniformNonroundWindowedBuffer
