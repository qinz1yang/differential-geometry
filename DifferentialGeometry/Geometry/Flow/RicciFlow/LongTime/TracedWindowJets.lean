module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedWindowPinching
public import DifferentialGeometry.Analysis.Pinching.Admissible
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

open DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_stage_unit_window_jets (θ K : ℝ) (hθ : 0 < θ) (hK : 0 < K) :
    ∃ J : ℕ → ℝ, (∀ m, 1 ≤ J m) ∧
      ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric) (p : P.Carrier)
        (U : TopologicalSpace.Opens P.Carrier),
        (U : Set P.Carrier) = riemannianBallOf g p 1 →
      ∀ B : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
        IsSolutionOn B (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) → B.metric 0 = g.restrictOpen U →
        (∀ s ∈ Icc (-θ) 0, ∀ x : U, curvDerivNormSq 0 (B.metric s) x ≤ K ^ 2) →
      ∃ pU : U, pU.val = p ∧
        (∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
          ∀ x ∈ riemannianClosedBallOf (B.metric 0) pU (1 / 8),
            curvDerivNorm m (B.metric s) x ≤ J m) ∧
        ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : U,
          x.val ∈ riemannianClosedBallOf g p (1 / 16) →
            curvDerivNorm m (B.metric s) x ≤ J m := by
  let D : ℕ → ℝ := fun m =>
    shiLocalUniformBound 3 m (K * (θ / 4))
        (((1 / 2) / (4 * Real.exp ((3 : ℝ) ^ 2 * K * θ))) * Real.sqrt K /
          (4 * Real.exp ((3 : ℝ) ^ 2 * K * (θ / 4)))) *
      K / Real.sqrt (θ / 4) ^ m
  let J : ℕ → ℝ := fun m => max 1 (D m)
  refine ⟨J, fun m => le_max_left _ _, ?_⟩
  intro P g p U hU B hB hzero hRm
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hp : p ∈ U := by
    change p ∈ (U : Set P.Carrier)
    rw [hU]
    change riemannianEDistOf g p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr zero_lt_one
  let pU : U := ⟨p, hp⟩
  have hhalf : riemannianClosedBallOf g p (1 / 2) ⊆ U := by
    intro x hx
    rw [hU]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have hcompact : IsCompact (riemannianClosedBallOf (B.metric 0) pU (1 / 2)) := by
    rw [hzero]
    exact FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset
      g U pU (1 / 2) hhalf
  have hshi := shi_curvDerivNorm_on_terminal_ball B hB
    (a := -θ) (b := 0) (K := K) (R := 1 / 2)
    (neg_lt_zero.mpr hθ) hK (by norm_num) Subset.rfl Subset.rfl pU hcompact
    (fun s hs x _ => hRm s hs x)
  have hinner (m : ℕ) (s : ℝ) (hs : s ∈ Icc (-(θ / 2)) 0)
      (x : U) (hx : x ∈ riemannianClosedBallOf (B.metric 0) pU (1 / 8)) :
      curvDerivNorm m (B.metric s) x ≤ J m := by
    have hb : curvDerivNorm m (B.metric s) x ≤ D m := by
      have hh := hshi m s (by simpa only [add_zero, neg_div] using hs) x
        (by simpa only [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] using hx)
      simpa [D, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using hh
    exact hb.trans (le_max_right _ _)
  refine ⟨pU, rfl, hinner, ?_⟩
  intro m s hs x hx
  have hball : riemannianBallOf g p (1 / 8) ⊆ U := by
    intro y hy
    rw [hU]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hxlt : riemannianEDistOf g pU x < ENNReal.ofReal (1 / 8) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 8)).mpr
      (by norm_num))
  have hxU := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    g U pU x hball hxlt
  apply hinner m s hs x
  rw [hzero]
  exact hxU.le

theorem exists_prepared_traced_window_pinching_and_jets
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (a₀ : ℝ) (Phi : ℝ → ℝ), 0 < a₀ ∧ DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ θ K : ℝ, ∀ hθ : 0 < θ, 0 < K →
      ∃ J : ℕ → ℝ, (∀ m, 1 ≤ J m) ∧
        ∀ {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
          (chain : History.PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
          F.tower = chain.tower → ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
          (R : ℝ) (hR : 0 < R),
          H.isTracedRegion t p (Real.sqrt R)⁻¹ (θ / R) (K * R) →
        let gN := scaleMetric R hR (H.stageMetric (H.activeStage t) t)
        let aMin := a₀ + (t : ℝ) - θ / R
        let Lambda := aMin * R
        0 < aMin ∧ 0 < Lambda ∧
          ∃ U : TopologicalSpace.Opens (H.stageAt t).Carrier,
            (U : Set (H.stageAt t).Carrier) =
              riemannianBallOf (H.stageMetric (H.activeStage t) t) p (Real.sqrt R)⁻¹ ∧
            (U : Set (H.stageAt t).Carrier) = riemannianBallOf gN p 1 ∧
          ∃ B : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
            IsSolutionOn B (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧ B.metric 0 = gN.restrictOpen U ∧
            (∀ s ∈ Icc (-θ) 0, ∀ x : U,
              curvDerivNormSq 0 (B.metric s) x ≤ K ^ 2 ∧
              curvatureOperatorLowerBoundAt (B.metric s) x
                (metricAlgebraicCurvatureTensorAt (B.metric s) x)
                (DifferentialGeometry.Analysis.rescalePinchingFunction Lambda Phi (metricScalarAt (B.metric s) x))) ∧
            ∃ pU : U, pU.val = p ∧
              (∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
                ∀ x ∈ riemannianClosedBallOf (B.metric 0) pU (1 / 8),
                  curvDerivNorm m (B.metric s) x ≤ J m) ∧
              ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : U,
                x.val ∈ riemannianClosedBallOf gN p (1 / 16) →
                  curvDerivNorm m (B.metric s) x ≤ J m := by
  obtain ⟨a₀, Phi, ha₀, hPhi, hpin⟩ := exists_prepared_traced_window_pinching P g
  refine ⟨a₀, Phi, ha₀, hPhi, ?_⟩
  intro θ K hθ hK
  obtain ⟨J, hJ, hjets⟩ := exists_stage_unit_window_jets θ K hθ hK
  refine ⟨J, hJ, ?_⟩
  intro pBase Γ chain F hTower n H t p R hR htraced gN aMin Lambda
  obtain ⟨hMin, hLambda, U, hU, B, hB, hzero, hcontrol⟩ :=
    hpin chain F hTower n t p R (Real.sqrt R)⁻¹ θ K hR hθ htraced
  have hball := riemannianBallOf_scaleMetric R hR
    (H.stageMetric (H.activeStage t) t) p (Real.sqrt R)⁻¹
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hR).ne'] at hball
  have hUnorm : (U : Set (H.stageAt t).Carrier) = riemannianBallOf gN p 1 :=
    hU.trans hball.symm
  obtain ⟨pU, hpU, hinner, hambient⟩ := hjets gN p U hUnorm B hB hzero
    (fun s hs x => (hcontrol s hs x).1)
  exact ⟨hMin, hLambda, U, hU, hUnorm, B, hB, hzero, hcontrol,
    pU, hpU, hinner, hambient⟩

end DifferentialGeometry.RicciFlow.LongTime

end

section LocalFlow

open DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_local_flow_of_unit_windows
    (X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (θ : ℝ) (hθ : 0 < θ) (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Lambda : ℕ → ℝ)
    (hLambdaTop : Tendsto Lambda atTop atTop)
    (J : ℕ → ℝ) (hJ : ∀ m, 1 ≤ J m)
    (hdata : ∀ n : ℕ,
      ∃ U : TopologicalSpace.Opens (X.obj n).M,
        (U : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint 1 ∧
      ∃ B : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
        IsSolutionOn B (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧ B.metric 0 = (X.obj n).metric.restrictOpen U ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x : U,
          curvatureOperatorLowerBoundAt (B.metric s) x
            (metricAlgebraicCurvatureTensorAt (B.metric s) x)
            (DifferentialGeometry.Analysis.rescalePinchingFunction (Lambda n) Phi (metricScalarAt (B.metric s) x))) ∧
        ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : U,
          x.val ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint (1 / 16) →
            curvDerivNorm m (B.metric s) x ≤ J m)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (Pl : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X Pl f) (M : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, M.domain n =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData maps n) :
    ∃ V : TopologicalSpace.Opens Pl.M, Pl.basepoint ∈ V ∧ PathConnectedSpace V ∧
      IsCompact (closure (V : Set Pl.M)) ∧
      ∃ N : ℕ, (∀ n, closure (V : Set Pl.M) ⊆ maps.source (n + N)) ∧
      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V,
        G 0 = Pl.metric.restrictOpen V ∧
        IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ / 2)) 0 (neg_nonpos.mpr (half_pos hθ).le)) ∧
        ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : V,
          metricAlgebraicCurvatureTensorAt (G s) x ∈
            algebraicCurvatureOperatorNonnegativeCone := by
  let U : ∀ n, TopologicalSpace.Opens (X.obj n).M := fun n => Classical.choose (hdata n)
  let B : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U n) :=
    fun n => Classical.choose ((Classical.choose_spec (hdata n)).2)
  have hUnorm (n : ℕ) : (U n : Set (X.obj n).M) =
      riemannianBallOf (X.obj n).metric (X.obj n).basepoint 1 :=
    (Classical.choose_spec (hdata n)).1
  have hB (n : ℕ) : IsSolutionOn (B n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) :=
    (Classical.choose_spec ((Classical.choose_spec (hdata n)).2)).1
  have hzero (n : ℕ) : (B n).metric 0 = (X.obj n).metric.restrictOpen (U n) :=
    (Classical.choose_spec ((Classical.choose_spec (hdata n)).2)).2.1
  have hwindowPinching (n : ℕ) (s : ℝ) (hs : s ∈ Icc (-θ) 0) (x : U n) :
      curvatureOperatorLowerBoundAt ((B n).metric s) x
        (metricAlgebraicCurvatureTensorAt ((B n).metric s) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Lambda n) Phi (metricScalarAt ((B n).metric s) x)) :=
    (Classical.choose_spec ((Classical.choose_spec (hdata n)).2)).2.2.1 s hs x
  have hambient (n m : ℕ) (s : ℝ) (hs : s ∈ Icc (-(θ / 2)) 0) (x : U n)
      (hx : x.val ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint (1 / 16)) :
      curvDerivNorm m ((B n).metric s) x ≤ J m :=
    (Classical.choose_spec ((Classical.choose_spec (hdata n)).2)).2.2.2 m s hs x hx
  clear_value U B
  have href : ∀ n, (M.domain n).referenceMetric = (M.domain n).limitMetric := fun n => by
    rw [hcanonical n]
    rfl
  obtain ⟨V, hp, hpath, hcompact, hnear⟩ :=
    maps.exists_precompact_neighborhood_with_image_in_ball M href
      (r := 1 / 16) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  let shift : ℕ → ℕ := fun n => n + N
  have hshift : StrictMono shift := fun i j hij => Nat.add_lt_add_right hij N
  let maps' := maps.compSubseq shift hshift
  let M' := M.compSubseq shift hshift
  have hcanonical' (n : ℕ) : M'.domain n =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData maps' n := by
    change (M.domain (shift n)).compSubseq shift hshift n = _
    rw [hcanonical (shift n)]
    rfl
  have hsource (n : ℕ) : (V : Set Pl.M) ⊆ (maps'.partialDiffeomorph n).source :=
    fun x hx => (hN' n).1 (subset_closure hx)
  have hsmallImage (n : ℕ) (x : V) :
      riemannianEDistOf (X.obj (f (shift n))).metric (X.obj (f (shift n))).basepoint
        (maps'.map n x.val) < ENNReal.ofReal (1 / 16) := (hN' n).2 x.val x.property
  have hmem (n : ℕ) (x : V) : maps'.map n x.val ∈ U (f (shift n)) := by
    change maps'.map n x.val ∈ (U (f (shift n)) : Set (X.obj (f (shift n))).M)
    rw [hUnorm (f (shift n))]
    exact (hsmallImage n x).trans_le
      (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 16 : ℝ) ≤ 1))
  let Ψ (n : ℕ) : V → U (f (shift n)) := fun x => ⟨maps'.map n x.val, hmem n x⟩
  have hΨ (n : ℕ) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Ψ n) := by
    intro x
    apply isLocalDiffeomorphAt_subtypeCodRestrict (hmem n)
    exact isLocalDiffeomorph_restrict_open V
      (fun z => (maps'.partialDiffeomorph n).isLocalDiffeomorphAt
        DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (hsource n z.property)) x
  let S (n : ℕ) := (B (f (shift n))).localPullback (Ψ n) (hΨ n)
  have hS (n : ℕ) : IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) := by
    let : SigmaCompactSpace (U (f (shift n))) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (U (f (shift n))).isOpen)
    exact (hB (f (shift n))).localPullback (Ψ n) (hΨ n)
  have hterminal (n : ℕ) (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      ((S n).metric 0).inner x v w =
        (X.obj (f (shift n))).metric.inner (maps'.partialDiffeomorph n x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps'.partialDiffeomorph n) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps'.partialDiffeomorph n) x w) := by
    have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Ψ n) x =
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps'.partialDiffeomorph n) x := by
      rw [← DifferentialGeometry.mfderiv_subtypeVal_comp
        (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (Ψ n) x]
      exact DifferentialGeometry.mfderiv_restrict_open (maps'.partialDiffeomorph n) V x
    change (localPullMetric ((B (f (shift n))).metric 0) (Ψ n) (hΨ n)).inner x v w = _
    rw [hzero (f (shift n)), localPullMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hd]
    rfl
  have hcurv : ∀ C : Set V, IsCompact C → ∀ m : ℕ,
      ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x ∈ C,
        curvDerivNorm m ((S n).metric s) x ≤ b := by
    intro C _hC m
    refine ⟨J m, zero_le_one.trans (hJ m), Eventually.of_forall ?_⟩
    intro n s hs x _hx
    change curvDerivNorm m
      (localPullMetric ((B (f (shift n))).metric s) (Ψ n) (hΨ n)) x ≤ J m
    rw [curvDerivNorm_localPullMetric]
    exact hambient (f (shift n)) m s hs (Ψ n x) (hsmallImage n x).le
  have hpinching : ∀ s ∈ Icc (-(θ / 2)) 0, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((S n).metric s) x
        (metricAlgebraicCurvatureTensorAt ((S n).metric s) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Lambda (f (shift n))) Phi
          (metricScalarAt ((S n).metric s) x)) := by
    intro s hs
    refine Eventually.of_forall fun n x => ?_
    have hsFull : s ∈ Icc (-θ) 0 := ⟨by linarith [hs.1], hs.2⟩
    change curvatureOperatorLowerBoundAt
      (localPullMetric ((B (f (shift n))).metric s) (Ψ n) (hΨ n)) x
      (metricAlgebraicCurvatureTensorAt
        (localPullMetric ((B (f (shift n))).metric s) (Ψ n) (hΨ n)) x)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Lambda (f (shift n))) Phi
        (metricScalarAt
          (localPullMetric ((B (f (shift n))).metric s) (Ψ n) (hΨ n)) x))
    rw [metricScalarAt_localPull]
    exact (curvatureOperatorLowerBoundAt_localPullMetric_iff
      ((B (f (shift n))).metric s) (Ψ n) (hΨ n) x _).mpr
      (hwindowPinching (f (shift n)) s hsFull (Ψ n x))
  have hLambdaSub : Tendsto (fun n => Lambda (f (shift n))) atTop atTop :=
    hLambdaTop.comp (hf.comp hshift).tendsto_atTop
  clear_value M' Ψ S
  obtain ⟨_σ, _hσ, G, hGzero, hGsol, hGnonnegative, _hGconv⟩ :=
    exists_nonnegative_solution_subsequence_of_pointed_terminal_pullback
      maps' M' hcanonical' V hsource S hS
      (a := -(θ / 2)) (b := 0) (by linarith)
      (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
      hterminal hcurv hPhi (fun n => Lambda (f (shift n)))
      hLambdaSub hpinching
  exact ⟨V, hp, hpath, hcompact, N, fun n => (hN' n).1,
    G, hGzero, hGsol, hGnonnegative⟩

theorem guard_stageLocalFlow
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (chain : History.PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = chain.tower) (θ K : ℝ) (hθ : 0 < θ) (hK : 0 < K)
    (idx : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (idx n)).toHistory.horizon)
    (y : ∀ n, ((F.tower.history (idx n)).toHistory.stageAt (t n)).Carrier)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (htrace : ∀ n, (F.tower.history (idx n)).toHistory.isTracedRegion (t n) (y n)
      (Real.sqrt (R n))⁻¹ (θ / R n) (K * R n))
    (hage : Tendsto (fun n => (t n : ℝ) * R n) atTop atTop)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (Pl : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun n =>
          { M := ((F.tower.history (idx n)).toHistory.stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((F.tower.history (idx n)).toHistory.stageMetric
                ((F.tower.history (idx n)).toHistory.activeStage (t n)) (t n)) } } :
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, M.domain n = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData maps n) :
    ∃ V : TopologicalSpace.Opens Pl.M, Pl.basepoint ∈ V ∧ PathConnectedSpace V ∧
      IsCompact (closure (V : Set Pl.M)) ∧
      ∃ N : ℕ, (∀ n, closure (V : Set Pl.M) ⊆ maps.source (n + N)) ∧
      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V,
        G 0 = Pl.metric.restrictOpen V ∧
        IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ / 2)) 0 (neg_nonpos.mpr (half_pos hθ).le)) ∧
        ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : V,
          metricAlgebraicCurvatureTensorAt (G s) x ∈
            algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨a₀, Phi, ha₀, hPhi, hwindow⟩ :=
    exists_prepared_traced_window_pinching_and_jets P g
  obtain ⟨J, hJ, hwindowN⟩ := hwindow θ K hθ hK
  have hLambdaPos (n : ℕ) : 0 < (a₀ + (t n : ℝ) - θ / R n) * R n :=
    (hwindowN chain F hTower (idx n) (t n) (y n) (R n) (hR n) (htrace n)).2.1
  have hLambdaLower (n : ℕ) : (t n : ℝ) * R n - θ ≤ (a₀ + (t n : ℝ) - θ / R n) * R n := by
    have ha := mul_nonneg ha₀.le (hR n).le
    have heq : (a₀ + (t n : ℝ) - θ / R n) * R n = a₀ * R n + (t n : ℝ) * R n - θ := by
      field_simp [(hR n).ne']
    rw [heq]
    linarith only [ha]
  have hLambdaTop : Tendsto (fun n => (a₀ + (t n : ℝ) - θ / R n) * R n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [hage.eventually_ge_atTop (A + θ)] with n hn
    exact (by linarith only [hn] : A ≤ (t n : ℝ) * R n - θ).trans (hLambdaLower n)
  have hdata : ∀ n : ℕ,
      ∃ U : TopologicalSpace.Opens ((F.tower.history (idx n)).toHistory.stageAt (t n)).Carrier,
        (U : Set ((F.tower.history (idx n)).toHistory.stageAt (t n)).Carrier) =
          riemannianBallOf (scaleMetric (R n) (hR n)
            ((F.tower.history (idx n)).toHistory.stageMetric
              ((F.tower.history (idx n)).toHistory.activeStage (t n)) (t n))) (y n) 1 ∧
      ∃ B : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
        IsSolutionOn B (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧ B.metric 0 = (scaleMetric (R n) (hR n)
            ((F.tower.history (idx n)).toHistory.stageMetric
              ((F.tower.history (idx n)).toHistory.activeStage (t n)) (t n))).restrictOpen U ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x : U,
          curvatureOperatorLowerBoundAt (B.metric s) x
            (metricAlgebraicCurvatureTensorAt (B.metric s) x)
            (DifferentialGeometry.Analysis.rescalePinchingFunction ((a₀ + (t n : ℝ) - θ / R n) * R n) Phi
              (metricScalarAt (B.metric s) x))) ∧
        ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : U,
          x.val ∈ riemannianClosedBallOf (scaleMetric (R n) (hR n)
            ((F.tower.history (idx n)).toHistory.stageMetric
              ((F.tower.history (idx n)).toHistory.activeStage (t n)) (t n))) (y n) (1 / 16) →
            curvDerivNorm m (B.metric s) x ≤ J m := by
    intro n
    have hw := hwindowN chain F hTower (idx n) (t n) (y n) (R n) (hR n) (htrace n)
    obtain ⟨_hMin, _hLambda, U, _hU, hUnorm, B, hB, hzero, hcontrol,
      _pU, _hpU, _hinner, hambient⟩ := hw
    exact ⟨U, hUnorm, B, hB, hzero, fun s hs x => (hcontrol s hs x).2, hambient⟩
  exact exists_local_flow_of_unit_windows _ θ hθ Phi hPhi
    (fun n => (a₀ + (t n : ℝ) - θ / R n) * R n) hLambdaTop J hJ hdata
    f hf Pl maps M hcanonical

end DifferentialGeometry.RicciFlow.LongTime

end

end LocalFlow
