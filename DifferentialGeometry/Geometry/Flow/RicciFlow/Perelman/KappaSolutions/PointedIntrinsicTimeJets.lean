module

public import DifferentialGeometry.Analysis.Calculus.Compactness.UniformCoordinateJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomialBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalExtensionUniformTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimSpatialJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedExtensionTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedUniformMetricTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniformTimeJetConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.TensorNorm
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.UniformJets
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PartialTensorPullback
import all Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance bufferedMixedTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance bufferedMixedCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance bufferedMixedSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance bufferedMixedC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance bufferedMixedC2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 2 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance bufferedMixedT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance bufferedMixedSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_normalized_klim_mixed_jet_bound
    (hdim : Module.finrank ℝ E = 3) (kappa A : ℝ) (hA : 0 ≤ A) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (F : PointedFlowData.{u, uE, uH} (I := I) D),
        KLim kappa F → F.S.scalar 0 F.basepoint = 1 →
        ∀ t : ℝ, t ≤ 0 → ∀ y : F.M,
          riemannianEDistOf (I := I) (F.S.metric 0) F.basepoint y ≤ ENNReal.ofReal A →
          DifferentiableWithinAt ℝ (fun s => Evolution.Curvature.mixedCurvatureTensor F.S D p q s y) (Set.Iic 0) t ∧
          Evolution.Curvature.mixedCurvatureNorm F.S D p q t y ≤ C := by
  classical
  obtain ⟨K, _, hspatial⟩ := exists_normalized_klim_spatial_jet_constants (I := I) hdim kappa
  choose P hP using fun j : ℕ => Evolution.Curvature.exists_mixed_curvature_jet_polynomials 3 p j
  let B : ℕ → ℝ := fun j => shiLocalUniformBound 3 j (K A) (Real.sqrt (K A)) * K A
  refine ⟨1 + Evolution.Curvature.curvatureJetPolynomialNormBound (P q) B, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  intro D F hK hbase t ht y hy
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdim_y : Module.finrank ℝ (TangentSpace I y) = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (F.S.metric t) y hdim_y
  have hON : ∀ i j, (F.S.metric t).inner y (basis i) (basis j) =
      if i = j then 1 else 0 := horth
  have hactual : DifferentiableWithinAt ℝ
        (fun s => Evolution.Curvature.mixedCurvatureTensor F.S D p q s y) (Set.Iic 0) t ∧
      ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (Evolution.Curvature.mixedCurvatureTensor F.S D p q t y) slots =
        MvPolynomial.eval (Evolution.Curvature.curvatureJetPolynomialValues F.S (p + 2 * q) t basis) (P q slots) := by
    rcases lt_or_eq_of_le ht with htneg | rfl
    · have htr : t ∈ D.regular := by simpa only [hK.regular_eq, Set.mem_Iio] using htneg
      obtain ⟨hdiff, hcomp⟩ := hP q F.S F.isSolution t htr y basis
      exact ⟨hdiff.differentiableWithinAt, hcomp⟩
    · have hreg : Set.Ioo (-1 : ℝ) 0 ⊆ D.regular := by
        intro s hs
        simpa only [hK.regular_eq, Set.mem_Iio] using hs.2
      exact Evolution.Curvature.mixedCurvature_polynomial_terminal_of_regular F.S F.isSolution p
        (by norm_num : (-1 : ℝ) < 0) hK.carrier_eq hreg P y basis
        (fun j s hs => hP j F.S F.isSolution s (hreg hs) y basis) q
  refine ⟨hactual.1, ?_⟩
  have hbound := Evolution.Curvature.norm_le_curvatureJetPolynomialNormBound F.S t basis hON (P q)
    (Evolution.Curvature.mixedCurvatureTensor F.S D p q t y) hactual.2 B
    (fun j _ => hspatial D F hK hbase A hA t ht j y hy)
  exact hbound.trans (le_add_of_nonneg_left zero_le_one)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance pointedBufferedTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance pointedBufferedCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance pointedBufferedSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance pointedBufferedC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance pointedBufferedT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance pointedBufferedSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance pointedBufferedTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

private local instance pointedBufferedMetricTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
private local instance pointedBufferedMetricCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance pointedBufferedMetricSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth

theorem exists_pointed_buffered_mixed_curvature_bounds
    (hdim : Module.finrank ℝ E = 3)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) i)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℕ → ℕ → ℝ, (∀ p q, 0 < B p q) ∧ ∃ N : ℕ, ∀ i ≥ N,
      riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A ⊆ Phi.source i ∧
      ∀ x ∈ riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A,
        riemannianEDistOf (I := I) ((X.term (phi i)).S.metric 0)
          (X.term (phi i)).basepoint (Phi.map i x) ≤ ENNReal.ofReal (2 * A) ∧
        ∀ p q : ℕ, ∀ t : ℝ, t ≤ 0 →
          DifferentiableWithinAt ℝ
            (fun s => Evolution.Curvature.mixedCurvatureTensor (X.term (phi i)).S X.D p q s (Phi.map i x)) (Iic 0) t ∧
          Evolution.Curvature.mixedCurvatureNorm (X.term (phi i)).S X.D p q t (Phi.map i x) ≤ B p q := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  choose B hB hbound using
    fun p q : ℕ => exists_normalized_klim_mixed_jet_bound (I := I)
      hdim kappa (2 * A) (by positivity) p q
  have hmetricComplete : RiemannianMetricComplete (I := I) (L.S.metric 0) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (L.atTime (I := I) 0) hcomplete⟩
  let K := riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint (A + 1)
  have hK : IsCompact K := hmetricComplete.closedEBall_isCompact L.basepoint (A + 1)
  have href (i : ℕ) : (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    rw [hcanonical i]
    rfl
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control C href K hK 1 zero_lt_one
  refine ⟨B, hB, N, fun i hi => ?_⟩
  have hin : riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A ⊆ K :=
    fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨fun x hx => (hN i hi).1 (hin hx), fun x hx => ?_⟩
  have hupper : ∀ y ∈ K, ∀ v : TangentSpace I y,
      ((X.term (phi i)).S.metric 0).inner (Phi.map i y)
          (mfderiv I I (Phi.map i) y v) (mfderiv I I (Phi.map i) y v) ≤
        (2 : ℝ) ^ 2 * (L.S.metric 0).inner y v v := by
    intro y hy v
    have herr := (abs_le.mp ((hN i hi).2 (y : L.M) hy v)).2
    change ((X.term (phi i)).S.metric 0).inner (Phi.map i (y : L.M))
      (mfderiv I I (Phi.map i) (y : L.M) v) (mfderiv I I (Phi.map i) (y : L.M) v) -
        (L.S.metric 0).inner y v v ≤ 1 * (L.S.metric 0).inner y v v at herr
    have hnonneg : 0 ≤ (L.S.metric 0).inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((L.S.metric 0).pos y v hv).le
    nlinarith
  have hxR : riemannianEDistOf (I := I) (L.S.metric 0) L.basepoint x <
      ENNReal.ofReal (A + 1) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < A + 1)).mpr (by linarith))
  have hdist := Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball
    (L.S.metric 0) ((X.term (phi i)).S.metric 0)
    ((Phi.atTime (L := L) 0).partialDiffeomorph i) L.basepoint x
    (by linarith : 0 < A + 1) (by norm_num : (0 : ℝ) < 2) (hN i hi).1 hupper hxR
  change riemannianEDistOf (I := I) ((X.term (phi i)).S.metric 0)
    (Phi.map i L.basepoint) (Phi.map i x) ≤
      ENNReal.ofReal 2 * riemannianEDistOf (I := I) (L.S.metric 0) L.basepoint x at hdist
  have hbase : Phi.map i L.basepoint = (X.term (phi i)).basepoint := Phi.basepoint_map i
  have hdistBase : riemannianEDistOf (I := I) ((X.term (phi i)).S.metric 0)
      (X.term (phi i)).basepoint (Phi.map i x) ≤
        ENNReal.ofReal 2 * riemannianEDistOf (I := I) (L.S.metric 0) L.basepoint x :=
    (congrArg (fun y => riemannianEDistOf (I := I) ((X.term (phi i)).S.metric 0)
      y (Phi.map i x)) hbase).symm.le.trans hdist
  have hball : riemannianEDistOf (I := I) ((X.term (phi i)).S.metric 0)
      (X.term (phi i)).basepoint (Phi.map i x) ≤ ENNReal.ofReal (2 * A) := by
    calc
      _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (I := I) (L.S.metric 0)
          L.basepoint x := hdistBase
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal A := mul_le_mul' le_rfl hx
      _ = ENNReal.ofReal (2 * A) := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  exact ⟨hball, fun p q t ht => hbound p q X.D (X.term (phi i))
    (hsource (phi i)) (hnormalized (phi i)) t ht (Phi.map i x) hball⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance fixedReferenceTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance fixedReferenceCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance fixedReferenceSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance fixedReferenceC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance fixedReferenceT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

local instance fixedReferenceMetricTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance fixedReferenceMetricCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance fixedReferenceMetricSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth

theorem exists_pointed_fixed_reference_equivalence
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    {a : ℝ} (ha : a ≤ 0) (K : Set L.M) (hK : IsCompact K)
    (C0 : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hc0 : ∀ i, C0.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) i)
    (Ca : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) a))
    (hca : ∀ i, Ca.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) a) i) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in atTop, K ⊆ Phi.source i ∧
      ∀ t ∈ Icc a 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
        B⁻¹ * (L.S.metric a).inner x v v ≤
          ((X.term (phi i)).S.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) ∧
        ((X.term (phi i)).S.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) ≤
          B * (L.S.metric a).inner x v v := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hd := (hsource 0).dimension_ge_two
    omega⟩
  obtain ⟨C, hC, hscalar⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_scalar_bound_on_compact C0 hc0 K hK
  have href (i : ℕ) : (Ca.domain i).referenceMetric = (Ca.domain i).limitMetric := by
    rw [hca i]
    rfl
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control Ca href K hK
    (1 / 2) (by norm_num)
  let H0 : ℝ := Real.exp (C * (-a))
  have hH0 : 0 < H0 := Real.exp_pos _
  have hH1 : 1 ≤ H0 := Real.one_le_exp (mul_nonneg hC.le (neg_nonneg.mpr ha))
  let B : ℝ := 2 * H0
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B, hB, ?_⟩
  filter_upwards [hscalar, Filter.eventually_ge_atTop N] with i hi hNi
  refine ⟨hi.1, ?_⟩
  intro t ht x hx v
  have hQ := (hN i hNi).2 (x : L.M) hx v
  change |((X.term (phi i)).S.metric a).inner (Phi.map i (x : L.M))
      (mfderiv I I (Phi.map i) (x : L.M) v) (mfderiv I I (Phi.map i) (x : L.M) v) -
      (L.S.metric a).inner x v v| ≤ (1 / 2 : ℝ) * (L.S.metric a).inner x v v at hQ
  have hQlo := (abs_le.mp hQ).1
  have hQhi := (abs_le.mp hQ).2
  have hscalarBound : (X.term (phi i)).S.scalar 0 (Phi.map i x) ≤ C :=
    (le_abs_self _).trans (hi.2 x hx)
  have htimeUpper := (hsource (phi i)).metric_inner_le ht.1 ht.2
    (Phi.map i x) (mfderiv I I (Phi.map i) x v)
  have htimeLower := (hsource (phi i)).metric_inner_le ht.2 (le_refl (0 : ℝ))
    (Phi.map i x) (mfderiv I I (Phi.map i) x v)
  have hexp := (hsource (phi i)).metric_inner_le_exp_terminal_bound ha
    (Phi.map i x) hscalarBound (mfderiv I I (Phi.map i) x v)
  have hweighted := mul_le_mul_of_nonneg_left htimeLower hH0.le
  have hnonneg : 0 ≤ (L.S.metric a).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((L.S.metric a).pos x v hv).le
  have hmul : (L.S.metric a).inner x v v ≤
      B * ((X.term (phi i)).S.metric t).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) := by
    change _ ≤ (2 * H0) * _
    change _ ≤ H0 * _ at hexp
    nlinarith
  refine ⟨?_, ?_⟩
  · calc
      B⁻¹ * (L.S.metric a).inner x v v ≤
          B⁻¹ * (B * ((X.term (phi i)).S.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hBpos.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
  · change _ ≤ (2 * H0) * _
    nlinarith

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance uniformCovTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance uniformCovCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance uniformCovSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance uniformCovC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance uniformCovC2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 2 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance uniformCovT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance uniformCovSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance uniformCovTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

local instance uniformCovMetricTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance uniformCovMetricCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance uniformCovMetricSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth
private local instance uniformCovMetricT2
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space P.M := P.t2

theorem exists_pointed_uniform_positive_covariant_bound
    (hdim : Module.finrank ℝ E = 3)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    {a : ℝ} (ha : a < 0)
    (C0 : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hc0 : ∀ i, C0.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) i)
    (Ca : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) a))
    (hca : ∀ i, Ca.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) a) i)
    (A : ℝ) (hA : 0 ≤ A) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Ico a 0,
      ∀ x ∈ riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (G i t) (L.S.metric a) x ≤ C := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hmetricComplete : RiemannianMetricComplete (I := I) (L.S.metric 0) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (L.atTime (I := I) 0) hcomplete⟩
  let K := riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A
  let Kbig := riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint (A + 1)
  have hK : IsCompact K := hmetricComplete.closedEBall_isCompact L.basepoint A
  have hKbig : IsCompact Kbig := hmetricComplete.closedEBall_isCompact L.basepoint (A + 1)
  have hdist : Continuous (fun x : L.M =>
      riemannianEDistOf (I := I) (L.S.metric 0) L.basepoint x) :=
    DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      (I := I) (L.S.metric 0) L.basepoint
  let U : TopologicalSpace.Opens L.M :=
    ⟨riemannianBallOf (I := I) (L.S.metric 0) L.basepoint (A + 1),
      isOpen_lt hdist continuous_const⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < A + 1)).mpr
      (by linarith : A < A + 1))
  have hUKbig : (U : Set L.M) ⊆ Kbig := by
    intro x hx
    change riemannianEDistOf (I := I) (L.S.metric 0) L.basepoint x ≤
      ENNReal.ofReal (A + 1)
    exact le_of_lt hx
  obtain ⟨Bm, hBm, hequiv⟩ := exists_pointed_fixed_reference_equivalence
    Phi hsource ha.le Kbig hKbig C0 hc0 Ca hca
  obtain ⟨W, hW, Nb, hNb⟩ := exists_pointed_buffered_mixed_curvature_bounds
    hdim Phi hsource hnormalized C0 hc0 hcomplete (A + 1) (by linarith)
  have hinitial := Geometry.Metric.Convergence.eventually_pointed_extension_positive_covariant_bound
    (Phi.atTime (L := L) a) Ca hca (fun i => G i a) Kbig hKbig
    (by
      filter_upwards [hG Kbig hKbig] with i hi
      obtain ⟨V, hV, hKV, hVsource, hpair⟩ := hi
      exact ⟨⟨V, hV⟩, hKV, hVsource, fun x hx v w => hpair a x hx v w⟩)
    p 1 zero_lt_one
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((hG Kbig hKbig).and (hequiv.and (hinitial.and (Filter.eventually_ge_atTop Nb))))
  let gSeq : ℕ → ℝ → SmoothRiemannianMetric I L.M := fun i t => G (i + N0) t
  have hgate (i : ℕ) := hN0 (i + N0) (by omega)
  have hUmap (i : ℕ) : (U : Set L.M) ⊆ Phi.source (i + N0) := by
    obtain ⟨V, _hV, hKV, hVsource, _hpair⟩ := (hgate i).1
    exact hUKbig.trans (hKV.trans hVsource)
  have hpair (i : ℕ) (t : ℝ) (x : L.M) (hx : x ∈ U)
      (v w : TangentSpace I x) :
      (gSeq i t).inner x v w =
        ((X.term (phi (i + N0))).S.metric t).inner (Phi.map (i + N0) x)
          (mfderiv I I (Phi.map (i + N0)) x v)
          (mfderiv I I (Phi.map (i + N0)) x w) := by
    obtain ⟨V, _hV, hKV, _hVsource, hVpair⟩ := (hgate i).1
    exact hVpair t x (hKV (hUKbig hx)) v w
  let Cjet : ℕ → ℝ := fun q =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) * W q 0
  have hCjet (q : ℕ) : 0 ≤ Cjet q := mul_nonneg (Real.sqrt_nonneg _) (hW q 0).le
  let KShi : ℝ := ∑ q ∈ Finset.range (p + 1), Cjet q
  have hKShi : 0 ≤ KShi := Finset.sum_nonneg fun q _ => hCjet q
  have hcurv (i q : ℕ) {t : ℝ} (ht : t ≤ 0) (x : L.M) (hx : x ∈ U) :
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (gSeq i t) x (2 + q)
        (Bounds.ricCovTower (I := I) (gSeq i t) (gSeq i t) q x)) ≤ Cjet q := by
    rw [@DifferentialGeometry.ricCovTower_normSq0S_localPullback E _ _ _ _ H _ I _
      L.M L.topology L.charted L.smooth L.t2 (X.term (phi (i + N0))).M
      (X.term (phi (i + N0))).topology (X.term (phi (i + N0))).charted
      (X.term (phi (i + N0))).smooth (X.term (phi (i + N0))).t2
      (X.term (phi (i + N0))).sigmaCompact (Phi.partialDiffeomorph (i + N0))
      U (hUmap i) (gSeq i t) ((X.term (phi (i + N0))).S.metric t)
      (hpair i t) q ⟨x, hx⟩]
    have htrace := Real.sqrt_le_sqrt (DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le
      (X.term (phi (i + N0))).S t q (Phi.map (i + N0) x))
    rw [Real.sqrt_mul (by positivity)] at htrace
    have hbound := ((hNb (i + N0) (hgate i).2.2.2).2 x (hUKbig hx)).2 q 0 t ht
    exact htrace.trans (mul_le_mul_of_nonneg_left hbound.2 (Real.sqrt_nonneg _))
  have hflow (i : ℕ) : ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U),
      IsSolutionOn S (X.D) ∧ ∀ t : ℝ, S.metric t = (gSeq i t).restrictOpen (I := I) U :=
    @Compactness.Solutions.exists_local_solution_of_pullback E _ _ _ _ H _ I _
      L.M L.topology L.charted L.smooth L.t2 (X.term (phi (i + N0))).M
      (X.term (phi (i + N0))).topology (X.term (phi (i + N0))).charted
      (X.term (phi (i + N0))).smooth (X.term (phi (i + N0))).t2
      (X.term (phi (i + N0))).sigmaCompact X.D (X.term (phi (i + N0))).S
      (X.term (phi (i + N0))).isSolution (Phi.partialDiffeomorph (i + N0)) U
      (hUmap i) (gSeq i) (hpair i)
  obtain ⟨Cw, hCw⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.covOrder_Ico_tail (I := I) (K := K) (U := U)
    (t0 := a) (omega := 0) (gSeq := gSeq) (gRef := L.S.metric a)
    hK U.isOpen hKU p Bm hBm KShi hKShi (fun _ => 1) (fun _ => zero_le_one)
    (-a) (fun _ => Bm)
    (by
      intro psi hpsi i t ht
      refine ⟨hBm, fun x hx v => ?_⟩
      rw [hpair i t x hx v v]
      exact (hgate i).2.1.2 t ⟨ht.1, ht.2.trans hpsi.2.le⟩ x (hUKbig hx) v)
    (fun _ _ => le_rfl)
    (by
      intro psi hpsi q hq i t ht x hx
      exact (hcurv i q (ht.2.trans hpsi.2.le) x hx).trans
        (Finset.single_le_sum (fun q _ => hCjet q)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))))
    (by
      intro psi hpsi q _hq _hqp i x hx t ht slots
      obtain ⟨S, hS, hmet⟩ := hflow i
      apply Compactness.Metric.TimeContinuity.metricCovDeriv_hasDerivAt_of_local_solution (gSeq i) (L.S.metric a)
        U S hS hmet q (x := ⟨x, hx⟩) (slots := slots)
      rw [(hsource 0).regular_eq]
      exact ht.2.trans_lt hpsi.2)
    (by
      intro q hq hqp i x hx
      exact (hgate i).2.2.1 q hq hqp x (hUKbig hx))
    (by
      intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]) p hp le_rfl
  refine ⟨max 0 Cw, le_max_left _ _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N0] with i hi
  intro t ht x hx
  have h := (hCw (i - N0) t ht x hx).trans (le_max_right 0 Cw)
  simpa only [gSeq, Nat.sub_add_cancel hi] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem eventually_uniform_chart_jet_bound
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (J : Set ℝ)
    (x₀ : M) {Kc : Set M} (hKc : IsCompact Kc)
    (hKchart : Kc ⊆ (chartAt H x₀).source) (r : ℕ)
    (hbdd : ∀ q : ℕ, q ≤ r → ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ t ∈ J, ∀ z ∈ Kc, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (G i t) gRef z ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ J, ∀ y ∈ Kc,
      ∀ j k : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G i t) x₀ j k)
          (extChartAt I x₀ y)‖ ≤ C := by
  classical
  choose C hC using fun q : Fin (r + 1) => hbdd q.val (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.eventually_all.mpr hC)
  let F : {i : ℕ // N ≤ i} × {t : ℝ // t ∈ J} → SmoothRiemannianMetric I M :=
    fun z => G z.1.val z.2.val
  obtain ⟨B, hB, hbound⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartGram_iter_le (I := I) gRef F x₀ hKc hKchart r
    (by
      intro q hq
      refine ⟨C ⟨q, by omega⟩, ?_⟩
      intro z x hx
      exact hN z.1.val z.1.property ⟨q, by omega⟩ z.2.val z.2.property x hx)
  refine ⟨B, hB, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  intro t ht y hy j k
  exact hbound (⟨i, hi⟩, ⟨t, ht⟩) y hy j k

local instance chartJetTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance chartJetCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance chartJetSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance chartJetC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance chartJetT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance chartJetSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

local instance chartJetMetricTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance chartJetMetricCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance chartJetMetricSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth

theorem exists_pointed_uniform_chart_jet_bound
    (hdim : Module.finrank ℝ E = 3)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    {a : ℝ} (ha : a < 0)
    (C0 : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hc0 : ∀ i, C0.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) i)
    (Ca : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) a))
    (hca : ∀ i, Ca.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) a) i)
    (A : ℝ) (hA : 0 ≤ A) (x₀ : L.M) {Kc : Set L.M} (hKc : IsCompact Kc)
    (hKchart : Kc ⊆ (chartAt H x₀).source)
    (hKball : Kc ⊆ riemannianClosedBallOf (I := I)
      (L.S.metric 0) L.basepoint A) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a 0, ∀ y ∈ Kc,
      ∀ j k : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G i t) x₀ j k)
          (extChartAt I x₀ y)‖ ≤ C := by
  classical
  have hregular : ∀ q : ℕ, q ≤ r → ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ t ∈ Ico a 0, ∀ z ∈ Kc,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (G i t) (L.S.metric a) z ≤ C := by
    intro q _hq
    rcases q.eq_zero_or_pos with rfl | hqpos
    · obtain ⟨B, hB, hEq⟩ := exists_pointed_fixed_reference_equivalence
        Phi hsource ha.le Kc hKc C0 hc0 Ca hca
      refine ⟨B * Real.sqrt (Module.finrank ℝ E : ℝ), ?_⟩
      filter_upwards [hEq, hG Kc hKc] with i hi hGi
      obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
      intro t ht z hz
      have hmetricEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Kc
          (L.S.metric a) (G i t) B := by
        refine ⟨hB, ?_⟩
        intro x hx v
        rw [hpair t x (hKU hx) v v]
        exact hi.2 t ⟨ht.1, ht.2.le⟩ x hx v
      exact DifferentialGeometry.Geometry.Metric.Convergence.covNorm0_le (I := I) (G i t) (L.S.metric a) z hB
        ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm hmetricEq).2 z hz)
    · obtain ⟨C, _hC, hbdd⟩ := exists_pointed_uniform_positive_covariant_bound
        hdim Phi hsource hnormalized hcomplete G hG ha C0 hc0 Ca hca A hA q hqpos
      refine ⟨C, ?_⟩
      filter_upwards [hbdd] with i hi
      exact fun t ht z hz => hi t ht z (hKball hz)
  obtain ⟨Breg, hBreg, hreg⟩ := eventually_uniform_chart_jet_bound
    G (L.S.metric a) (Ico a 0) x₀ hKc hKchart r hregular
  have hterminal : ∀ q : ℕ, q ≤ r → ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ t ∈ ({0} : Set ℝ), ∀ z ∈ Kc,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (G i t) (L.S.metric 0) z ≤ C := by
    intro q hq
    obtain ⟨Cself, hself⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I)
      hKc q (L.S.metric 0) (L.S.metric 0)
    have hclose := Geometry.Metric.Convergence.eventually_pointed_extension_metric_close
      (Phi.atTime (L := L) 0) C0 hc0 (fun i => G i 0) Kc hKc
      (by
        filter_upwards [hG Kc hKc] with i hi
        obtain ⟨U, hU, hKU, hUsource, hpair⟩ := hi
        exact ⟨⟨U, hU⟩, hKU, hUsource, fun x hx v w => hpair 0 x hx v w⟩)
      r 1 zero_lt_one
    refine ⟨Cself + 1, ?_⟩
    filter_upwards [hclose] with i hi
    intro t ht z hz
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add (I := I) q (G i 0) (L.S.metric 0)
      (L.S.metric 0) z).trans (add_le_add (hself z hz)
        ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hKc hq (G i 0)
          (L.S.metric 0) (L.S.metric 0) hz).trans hi.le))
  obtain ⟨Bzero, _hBzero, hzero⟩ := eventually_uniform_chart_jet_bound
    G (L.S.metric 0) {0} x₀ hKc hKchart r hterminal
  refine ⟨max Breg Bzero, hBreg.trans (le_max_left _ _), ?_⟩
  filter_upwards [hreg, hzero] with i hiReg hiZero
  intro t ht y hy j k
  rcases ht.2.lt_or_eq with htneg | rfl
  · exact (hiReg t ⟨ht.1, htneg⟩ y hy j k).trans (le_max_left _ _)
  · exact (hiZero 0 (mem_singleton 0) y hy j k).trans (le_max_right _ _)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

open DifferentialGeometry.Analysis.Calculus


noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance spatialUniformTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance spatialUniformCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance spatialUniformSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance spatialUniformC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance spatialUniformT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance spatialUniformSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

local instance spatialUniformMetricTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance spatialUniformMetricCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance spatialUniformMetricSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth

variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
  (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
  {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
  (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
  (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
    ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
      (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
  {a : ℝ}
  (hconv : ∀ t ∈ Icc a 0,
    ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
      ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (I := I) (Phi.atTime (L := L) t) k)

include hsource hG hconv

theorem pointed_extension_inner_uniform_on_closed_time
    (ha : a ≤ 0) (x : L.M) (v w : TangentSpace I x) :
    TendstoUniformlyOn (fun i t => (G i t).inner x v w)
      (fun t => (L.S.metric t).inner x v w) atTop (Icc a 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let S : ℝ := (L.S.metric 0).inner x (v + w) (v + w) +
    (L.S.metric 0).inner x v v + (L.S.metric 0).inner x w w
  have hnonneg (z : TangentSpace I x) : 0 ≤ (L.S.metric 0).inner x z z := by
    by_cases hz : z = 0
    · subst z
      simp
    · exact ((L.S.metric 0).pos x z hz).le
  have hS : 0 ≤ S := add_nonneg (add_nonneg (hnonneg (v + w)) (hnonneg v)) (hnonneg w)
  let δ : ℝ := ε / (S + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : δ * S < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < S + 1)]
    nlinarith
  filter_upwards [pointed_metric_quadratic_uniform_on_closed_time
    Phi hsource ha {x} isCompact_singleton hconv δ hδ, hG {x} isCompact_singleton]
    with i hi hGi
  obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
  intro t ht
  have hquad (z : TangentSpace I x) :
      |(G i t).inner x z z - (L.S.metric t).inner x z z| ≤
        δ * (L.S.metric 0).inner x z z := by
    rw [hpair t x (hKU (mem_singleton x)) z z]
    exact hi.2 t ht x (mem_singleton x) z
  have huv := abs_le.mp (hquad (v + w))
  have hv := abs_le.mp (hquad v)
  have hw := abs_le.mp (hquad w)
  rw [DifferentialGeometry.Geometry.Metric.Convergence.metric_add_self (G i t) x v w, DifferentialGeometry.Geometry.Metric.Convergence.metric_add_self (L.S.metric t) x v w] at huv
  have hbound : |(G i t).inner x v w - (L.S.metric t).inner x v w| ≤ δ * S := by
    rw [abs_le]
    dsimp only [S]
    constructor <;> nlinarith [mul_nonneg hδ.le hS]
  simpa only [Real.dist_eq, abs_sub_comm] using hbound.trans_lt hsmall

theorem pointed_spatial_jets_uniform_on_closed_time
    (hdim : Module.finrank ℝ E = 3)
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (ha : a < 0) (A : ℝ) (hA : 0 ≤ A) (x₀ : L.M)
    (j k : Fin (Module.finrank ℝ E))
    {U : Set E} (hU : IsOpen U) (hchart : U ⊆ (extChartAt I x₀).target)
    (hball : ∀ y ∈ U, (extChartAt I x₀).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G i t) x₀ j k) y -
        iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.S.metric t) x₀ j k) y‖ ≤ ε := by
  obtain ⟨C0, hc0⟩ := hconv 0 ⟨ha.le, le_rfl⟩
  obtain ⟨Ca, hca⟩ := hconv a ⟨le_rfl, ha.le⟩
  apply uniform_spatial_jets_on_compact_time_of_local_bounds hU isCompact_Icc
    (fun i t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G i t) x₀ j k)
    (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.S.metric t) x₀ j k)
    (fun i t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (G i t) x₀ j k).mono hchart)
    (fun t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (L.S.metric t) x₀ j k).mono hchart)
    ?_ ?_ ?_ hK hKU r
  · intro y _hy
    change ContinuousOn (fun t => (L.S.metric t).inner ((extChartAt I x₀).symm y)
      (chartBasisVecFiber (I := I) x₀ j ((extChartAt I x₀).symm y))
      (chartBasisVecFiber (I := I) x₀ k ((extChartAt I x₀).symm y))) (Icc a 0)
    apply (L.isSolution.smoothMetric.coeff_cont _ _ _).mono
    intro t ht
    rw [(hsource 0).carrier_eq]
    exact ht.2
  · intro q K' hK' hK'U
    let Kc : Set L.M := (extChartAt I x₀).symm '' K'
    have hKc : IsCompact Kc := hK'.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) x₀).mono (hK'U.trans hchart))
    have hKcChart : Kc ⊆ (chartAt H x₀).source := by
      rintro _ ⟨y, hy, rfl⟩
      have hs := (extChartAt I x₀).map_target (hchart (hK'U hy))
      rwa [extChartAt_source_eq_chartAt_source] at hs
    have hKcBall : Kc ⊆ riemannianClosedBallOf (I := I)
        (L.S.metric 0) L.basepoint A := by
      rintro _ ⟨y, hy, rfl⟩
      exact hball y (hK'U hy)
    obtain ⟨B, _hB, hbdd⟩ := exists_pointed_uniform_chart_jet_bound
      hdim Phi hsource hnormalized hcomplete G hG ha C0 hc0 Ca hca
      A hA x₀ hKc hKcChart hKcBall q
    refine ⟨B, ?_⟩
    filter_upwards [hbdd] with i hi
    intro t ht y hy
    have h := hi t ht ((extChartAt I x₀).symm y) (mem_image_of_mem _ hy) j k
    simpa only [(extChartAt I x₀).right_inv (hchart (hK'U hy))] using h
  · intro y _hy
    exact pointed_extension_inner_uniform_on_closed_time Phi hsource G hG hconv ha.le
      ((extChartAt I x₀).symm y)
      (chartBasisVecFiber (I := I) x₀ j ((extChartAt I x₀).symm y))
      (chartBasisVecFiber (I := I) x₀ k ((extChartAt I x₀).symm y))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem pointed_time_jets_uniform_on_closed_time
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.S.metric s))
    (hB : ∀ n q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Iic 0) s)
    (hC : ∀ q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Iic 0) s)
    {a : ℝ} (ha : a < 0)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ D : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (V : TopologicalSpace.Opens L.M) (hV : IsCompact (closure (V : Set L.M)))
    (p : V) (A : ℝ) (hA : 0 ≤ A)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hball : ∀ y ∈ U, (extChartAt I (p : L.M)).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y‖ ≤ ε := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hG (closure (V : Set L.M)) hV)
  let G' : ℕ → ℝ → SmoothRiemannianMetric I L.M := fun n => G (n + N₀)
  have hVsource (n : ℕ) : (V : Set L.M) ⊆ Phi.source (n + N₀) := by
    obtain ⟨W, _hW, hVW, hWs, _hpair⟩ := hN₀ (n + N₀) (by omega)
    exact subset_closure.trans (hVW.trans hWs)
  have hpair (n : ℕ) (t : ℝ) (x : L.M) (hx : x ∈ V) (v w : TangentSpace I x) :
      (G' n t).inner x v w = ((X.term (phi (n + N₀))).S.metric t).inner
        (Phi.map (n + N₀) x) (mfderiv I I (Phi.map (n + N₀)) x v)
        (mfderiv I I (Phi.map (n + N₀)) x w) := by
    obtain ⟨W, _hW, hVW, _hWs, hp⟩ := hN₀ (n + N₀) (by omega)
    exact hp t x (hVW (subset_closure hx)) v w
  have hflow (n : ℕ) : ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V),
      IsSolutionOn T (X.D) ∧ ∀ t, T.metric t = (G' n t).restrictOpen (I := I) V :=
    @Compactness.Solutions.exists_local_solution_of_pullback E _ _ _ _ H _ I _
      L.M L.topology L.charted L.smooth L.t2 (X.term (phi (n + N₀))).M
      (X.term (phi (n + N₀))).topology (X.term (phi (n + N₀))).charted
      (X.term (phi (n + N₀))).smooth (X.term (phi (n + N₀))).t2
      (X.term (phi (n + N₀))).sigmaCompact X.D (X.term (phi (n + N₀))).S
      (X.term (phi (n + N₀))).isSolution (Phi.partialDiffeomorph (n + N₀)) V
      (hVsource n) (G' n) (hpair n)
  choose T hT hmetric using hflow
  have hgram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G' n t) (p : L.M) i j) y -
          iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.S.metric t) (p : L.M) i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_spatial_jets_uniform_on_closed_time Phi hsource G hG hconv
      hdim hnormalized hcomplete ha A hA (p : L.M) i j hU
      (hUt.trans (DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset V p)) hball hQ hQU m ε hε
    exact ⟨N, fun n hn t ht y hy => hN (n + N₀) (by omega) t ht y hy⟩
  intro ε hε
  obtain ⟨N, hN⟩ := local_extensions_uniform_mixed_coordinate_jets V T hT L.S L.isSolution
    (hsource 0).carrier_eq (hsource 0).regular_eq G' hmetric
    (fun n => B (n + N₀)) C (fun n => hBzero (n + N₀)) hCzero
    (fun n => hB (n + N₀)) hC isCompact_Icc (fun _ ht => ht.2) p hU hUt hgram
    hK hKU r q slots ε hε
  refine ⟨N + N₀, fun n hn t ht y hy => ?_⟩
  have hh := hN (n - N₀) (by omega) t ht y hy
  simpa only [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hh

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem pointed_time_jets_uniform_on_compact_closedWindow
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hgram : ∀ (p : P.M) (i j : Fin (Module.finrank ℝ E)), ∀ Q : Set E,
      IsCompact Q → Q ⊆ (extChartAt I p).target → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G n t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.metric t) p i j) y‖ ≤ ε)
    (V : TopologicalSpace.Opens P.M) (hV : IsCompact (closure (V : Set P.M)))
    (p : V) {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y‖ ≤ ε := by
  classical
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hG (closure (V : Set P.M)) hV)
  let G' : ℕ → ℝ → SmoothRiemannianMetric I P.M := fun n => G (n + N₀)
  have hVsource (n : ℕ) : (V : Set P.M) ⊆ Phi.source (n + N₀) := by
    obtain ⟨W, _hW, hVW, hWs, _hpair⟩ := hN₀ (n + N₀) (by omega)
    exact subset_closure.trans (hVW.trans hWs)
  have hpair (n : ℕ) (t : ℝ) (x : P.M) (hx : x ∈ V) (v w : TangentSpace I x) :
      (G' n t).inner x v w = ((X.term (phi (n + N₀))).S.metric t).inner
        (Phi.map (n + N₀) x) (mfderiv I I (Phi.map (n + N₀)) x v)
        (mfderiv I I (Phi.map (n + N₀)) x w) := by
    obtain ⟨W, _hW, hVW, _hWs, hp⟩ := hN₀ (n + N₀) (by omega)
    exact hp t x (hVW (subset_closure hx)) v w
  have hflow (n : ℕ) : ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V),
      IsSolutionOn T (X.D) ∧ ∀ t, T.metric t = (G' n t).restrictOpen (I := I) V :=
    @Compactness.Solutions.exists_local_solution_of_pullback E _ _ _ _ H _ I _
      P.M P.topology P.charted P.smooth P.t2 (X.term (phi (n + N₀))).M
      (X.term (phi (n + N₀))).topology (X.term (phi (n + N₀))).charted
      (X.term (phi (n + N₀))).smooth (X.term (phi (n + N₀))).t2
      (X.term (phi (n + N₀))).sigmaCompact X.D (X.term (phi (n + N₀))).S
      (X.term (phi (n + N₀))).isSolution (Phi.partialDiffeomorph (n + N₀)) V
      (hVsource n) (G' n) (hpair n)
  choose T hT hmetric using hflow
  have hgram' (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G' n t) (p : P.M) i j) y -
          iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.metric t) (p : P.M) i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram p i j Q hQ
      (hQU.trans (hUt.trans (DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset V p))) m ε hε
    exact ⟨N, fun n hn t ht y hy => hN (n + N₀) (by omega) t ht y hy⟩
  intro ε hε
  obtain ⟨N, hN⟩ := local_extensions_uniform_mixed_coordinate_jets_on_closedWindow V T hT L hL
    hac hcb (fun _ => hslab) (fun _ => hregular) hslab₀ hregular₀ G' hmetric
    (fun n => B (n + N₀)) C (fun n => hBzero (n + N₀)) hCzero
    (fun n => hB (n + N₀)) hC hJ hJb p hU hUt hgram' hK hKU r q slots ε hε
  refine ⟨N + N₀, fun n hn t ht y hy => ?_⟩
  have hh := hN (n - N₀) (by omega) t ht y hy
  simpa only [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hh

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem pointed_error_jets_uniform_on_compacts
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) 0))
    (hconnected : ConnectedSpace L.M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.S.metric s))
    (hB : ∀ n q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Iic 0) s)
    (hC : ∀ q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Iic 0) s)
    {a : ℝ} (ha : a < 0)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ D : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (K : Set L.M) (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (L.S.metric t) (L.S.metric t) x ≤ ε := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace L.M := hconnected
  have hc : RiemannianMetricComplete (I := I) (L.S.metric 0) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (L.atTime (I := I) 0) hcomplete⟩
  obtain ⟨V, hKV, hV, A, hA, hVA⟩ :=
    Geometry.Metric.exists_precompact_bounded_comparison_open (L.S.metric 0) hc L.basepoint hK
  let F : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 :=
    fun n t => B n q t - C q t
  apply DifferentialGeometry.Geometry.Metric.uniform_on_compact_of_restricted_chart_bounds (I := I) V hK hKV
    (fun n t x => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) r (F n t)
      (L.S.metric t) (L.S.metric t) x) (Icc a 0)
  intro p Q hQ hQt
  have hU := isOpen_extChartAt_target (I := I) p
  have hUt := DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset (I := I) V p
  have hball : ∀ y ∈ (extChartAt I p).target, (extChartAt I (p : L.M)).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.metric 0) L.basepoint A := by
    intro y hy
    rw [← Geometry.Metric.extChartAt_subtype_symm_eq (I := I) V p hy]
    exact hVA ((extChartAt I p).symm y).property
  have hcoord (slots : Fin 2 → Fin (Module.finrank ℝ E))
      (Q' : Set E) (hQ' : IsCompact Q') (hQ't : Q' ⊆ (extChartAt I p).target)
      (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ Q',
        ‖iteratedFDeriv ℝ m (fun z => F n t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_time_jets_uniform_on_closed_time hdim Phi hsource hnormalized
      hcomplete G hG B C hBzero hCzero hB hC ha hconv V hV p A hA.le hU
      (fun _ hy => hy) hball hQ' hQ't m q slots ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    have hBc := Tensor.tensor_field_chart_components_contDiffOn (B n q t) (p : L.M) hUt slots
    have hCc := Tensor.tensor_field_chart_components_contDiffOn (C q t) (p : L.M) hUt slots
    have heq : (fun z => F n t ((extChartAt I (p : L.M)).symm z)
        (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
          ((extChartAt I (p : L.M)).symm z))) =
        (fun z => B n q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z)) -
        C q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) := by
      funext z
      rfl
    have hsub := iteratedFDeriv_sub_apply (i := m)
      ((hBc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
      ((hCc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
    rw [heq]
    have hh := hN n hn t ht y hy
    rw [← hsub] at hh
    exact hh
  exact uniform_tensor02_covariant_norm_on_compact_time L.S L.isSolution
    (hsource 0).carrier_eq (hsource 0).regular_eq isCompact_Icc
    (fun _ ht => ht.2) F (p : L.M) hU hUt hcoord hQ hQt r

theorem exists_pointed_uniform_error_jets
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hlimit : KLim (I := I) κ L)
    (hconv : ∀ t : ℝ, t ≤ 0 →
      ∃ D : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric I L.M,
    ∃ J : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2,
      (∀ i t, J i 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G i t) - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.S.metric t)) ∧
      (∀ i q t, t ≤ 0 → ∀ x : L.M,
        HasDerivWithinAt (fun s => J i q s x) (J i (q + 1) t x) (Iic 0) t) ∧
      (∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
            (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
              (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) ∧
      ∀ a : ℝ, a < 0 → ∀ K : Set L.M, IsCompact K → ∀ r q : ℕ,
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a 0, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) r (J i q t)
            (L.S.metric t) (L.S.metric t) x ≤ ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨G, B, hBzero, hBderiv, hG⟩ :=
    exists_pointed_extension_time_jets Phi hlimit.carrier_eq hlimit.regular_eq
  obtain ⟨C, hCzero, hCderiv⟩ :=
    Evolution.Metric.exists_ancient_ordinary_metric_time_jets L.S L.isSolution hlimit.carrier_eq hlimit.regular_eq
  let B' : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := B
  let C' : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := C
  let J : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 :=
    fun i q t => B' i q t - C' q t
  refine ⟨G, J, ?_, ?_, hG, ?_⟩
  · intro i t
    change B' i 0 t - C' 0 t = _
    exact congrArg₂ (fun A C : Tensor0SField (I := I) (M := L.M) (n := ∞) 2 => A - C)
      (hBzero i t) (hCzero t)
  · intro i q t ht x
    change HasDerivWithinAt (fun s => B' i q s x - C' q s x)
      (B' i (q + 1) t x - C' (q + 1) t x) (Iic 0) t
    exact (hBderiv i q t ht x).sub (hCderiv q t ht x).2
  · intro a ha K hK r q
    exact pointed_error_jets_uniform_on_compacts hdim Phi hsource hnormalized
      (hlimit.complete 0 (by rw [hlimit.carrier_eq]; exact (le_rfl : (0 : ℝ) ≤ 0)))
      hlimit.connected G hG
      B' C' hBzero hCzero hBderiv (fun q t ht x => (hCderiv q t ht x).2)
      ha (fun t ht => hconv t ht.2) K hK r q

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem pointed_error_jets_uniform_on_compact_closedWindow
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hgram : ∀ (p : P.M) (i j : Fin (Module.finrank ℝ E)), ∀ Q : Set E,
      IsCompact Q → Q ⊆ (extChartAt I p).target → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G n t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.metric t) p i j) y‖ ≤ ε)
    (K : Set P.M) (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (L.metric t) (L.metric t) x ≤ ε := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  obtain ⟨W, hW, hKW, _hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let V : TopologicalSpace.Opens P.M := ⟨W, hW⟩
  let F : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2 :=
    fun n t => B n q t - C q t
  apply DifferentialGeometry.Geometry.Metric.uniform_on_compact_of_restricted_chart_bounds (I := I) V hK hKW
    (fun n t x => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) r (F n t)
      (L.metric t) (L.metric t) x) J
  intro p Q hQ hQt
  have hU := isOpen_extChartAt_target (I := I) p
  have hUt := DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset (I := I) V p
  have hcoord (slots : Fin 2 → Fin (Module.finrank ℝ E))
      (Q' : Set E) (hQ' : IsCompact Q') (hQ't : Q' ⊆ (extChartAt I p).target)
      (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q',
        ‖iteratedFDeriv ℝ m (fun z => F n t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_time_jets_uniform_on_compact_closedWindow Phi L hL
      hac hcb hslab hregular hslab₀ hregular₀ G hG B C hBzero hCzero hB hC
      hJ hJb hgram V hWc p hU Subset.rfl hQ' hQ't m q slots ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    have hBc := Tensor.tensor_field_chart_components_contDiffOn (B n q t) (p : P.M) hUt slots
    have hCc := Tensor.tensor_field_chart_components_contDiffOn (C q t) (p : P.M) hUt slots
    have heq : (fun z => F n t ((extChartAt I (p : P.M)).symm z)
        (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
          ((extChartAt I (p : P.M)).symm z))) =
        (fun z => B n q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z)) -
        C q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) := by
      funext z
      rfl
    have hsub := iteratedFDeriv_sub_apply (i := m)
      ((hBc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
      ((hCc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
    rw [heq]
    have hh := hN n hn t ht y hy
    rw [← hsub] at hh
    exact hh
  exact uniform_tensor02_covariant_norm_on_compact_time_of_closed_interval L hL
    hac hcb hslab₀ hregular₀ hJ hJb F (p : P.M) hU hUt hcoord hQ hQt r

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
