module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceCurvature
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceMetric
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlicePinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckTrace
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section CurvaturePinching

open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.RicciFlow
open scoped _root_.Manifold ContDiff ENNReal NNReal

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem pinch_on_trace (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (s : RegularSlice F.observation) (U : TopologicalSpace.Opens s.stage.Carrier)
        (a : Icc (0 : ℝ) s.history.horizon)
        (E : RegularOpenBackwardTraceWithCrossings s.history (s.history.activeStage a) U)
    (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
        (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
          S.metric v =
            localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
              (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                (Fin.le_last _))
              (E.atStage_isLocalDiffeomorph _ _ _)) →
        ∀ v : Icc (0 : ℝ) s.history.horizon, a ≤ v → ∀ q : U,
          SectionalBoundedBelowAt (S.metric v) q
            (-(Phi (metricScalarAt (S.metric v) q))) := by
  obtain ⟨Phi, hPhi, hpin⟩ := hpinchS Hp
  refine ⟨Phi, hPhi, fun s U a E S hbind v hav q => ?_⟩
  rw [hbind v hav]
  apply sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt
  rw [curvatureOperatorLowerBoundAt_localPullMetric_iff, metricScalarAt_localPull]
  exact hpin s v (by change (v : ℝ) ≤ s.time; exact v.2.2) _

theorem C1_core (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ Λ : ℝ, 0 < Λ →
      ∀ (s : RegularSlice F.observation) (x : s.stage.Carrier),
      (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∀ (U : TopologicalSpace.Opens s.stage.Carrier) (_hxU : x ∈ U)
        (a : Icc (0 : ℝ) s.history.horizon)
        (E : RegularOpenBackwardTraceWithCrossings s.history (s.history.activeStage a) U)
        (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
        (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ →
        (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
          S.metric v =
            localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
              (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                (Fin.le_last _))
              (E.atStage_isLocalDiffeomorph _ _ _)) →
        (∀ v ∈ Icc (s.time - (metricScalarAt s.metric x)⁻¹) s.time, ∀ q : U,
          metricScalarAt (S.metric v) q ≤ Λ * metricScalarAt s.metric x) →
        ∀ v ∈ Icc (s.time - (metricScalarAt s.metric x)⁻¹) s.time, ∀ q : U,
          SectionalBoundedBelowAt (S.metric v) q
            (-(Phi (Λ * metricScalarAt s.metric x) / metricScalarAt s.metric x *
              metricScalarAt s.metric x)) := by
  obtain ⟨Phi, hPhi, hpin⟩ := pinch_on_trace Hp
  refine ⟨Phi, hPhi, fun Λ _hΛ s x hR U _hxU a E S ha hbind hscal v hv q => ?_⟩
  have hRx : 0 < metricScalarAt s.metric x :=
    lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR
  have h0 : 0 ≤ v := by
    have := a.2.1
    rw [ha] at this
    exact this.trans hv.1
  have hvh : v ≤ s.history.horizon := hv.2.trans (sliceTop s).2.2
  let v' : Icc (0 : ℝ) s.history.horizon := ⟨v, h0, hvh⟩
  have hav : a ≤ v' := by
    change (a : ℝ) ≤ v
    rw [ha]
    exact hv.1
  exact (hpin s U a E S hbind v' hav q).mono
    (DifferentialGeometry.Analysis.AdmissiblePinchingFunction.neg_mul_div_mul_le_neg hPhi hRx
      (hscal v hv q))

end CurvaturePinching

section NeckScalar

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : SolutionBasic.SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M}

theorem strongNeck_scalar_sub_le (nk : StrongNeck S D eps x t) {r : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 0) (z : Cylinder) (hz : z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
    |(S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) (nk.map z) - (1 - r)⁻¹| ≤
      2400 * eps := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps < 1 / 11 := nk.eps_small
  let O : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Geometry.Neck.CylinderModel O.isOpen)
  let _ : T2Space O := inferInstance
  let _ : IsManifold Geometry.Neck.CylinderModel ∞ O := inferInstance
  let _ : IsManifold Geometry.Neck.CylinderModel 1 O := IsManifold.of_le (n := ∞) (by decide)
  let _ : BoundarylessManifold Geometry.Neck.CylinderModel O := inferInstance
  let f : O → M := fun z => nk.map z.val
  have hf : IsLocalDiffeomorph Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel ∞ f := by
    intro z
    exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val O z).comp ThreeManifold.CapCore.ThreeSpaceModel M
      (nk.map.isLocalDiffeomorphAt Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel ∞ (nk.domain z.property))
  have hfd (z : O) (v : TangentSpace Geometry.Neck.CylinderModel z) :
      mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel f z v = mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val v := by
    change mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel (nk.map ∘ (Subtype.val : O → Cylinder)) z v = _
    have hd := (nk.map.contMDiffOn_toFun.contMDiffAt
      (nk.map.open_source.mem_nhds (nk.domain z.property))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp z hd
      (DifferentialGeometry.hasMFDerivAt_subtype_val O z).mdifferentiableAt]
    simp only [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
  let G : SmoothRiemannianMetric Geometry.Neck.CylinderModel O :=
    localPullMetric (rescaledMetric S t Q hQ r) f hf
  have hG (z : O) (v w : TangentSpace Geometry.Neck.CylinderModel z) :
      G.inner z v w = (rescaledMetric S t Q hQ r).inner (nk.map z.val)
        (mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val v) (mfderiv Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val w) := by
    dsimp only [G]
    rw [localPullMetric_inner, hfd, hfd]
  let gRef : SmoothRiemannianMetric Geometry.Neck.CylinderModel O := (nk.cylinder.metric r).restrictOpen O
  let y : O := ⟨z, hz⟩
  have horder : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hinv : (2 : ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps0).2
      linarith
    exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  have hclose : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k G gRef gRef y ≤ eps := by
    intro k hk
    calc
      metricDerivNorm k G gRef gRef y = _ :=
        nk.comparison.metricDerivNorm_of_local_metric O subset_rfl r G hG k y
      _ ≤ eps :=
        nk.comparison.close k 0 (by simpa using hk.trans horder) r hr y.val y.property
  have hcyl : nk.cylinder.metric r = Geometry.Neck.cylinderReferenceMetric r :=
    nk.cylinder.metric_eq_cylinderReferenceMetric hr.2
  have hrefSharp (w : TangentSpace Geometry.Neck.CylinderModel y) :
      ricciSharp gRef y w = ricciSharp (nk.cylinder.metric r) (y : Cylinder) w := by
    have hh := ricciSharp_restrictOpen (nk.cylinder.metric r) O y w
    rw [mfderiv_subtype_val] at hh
    exact hh
  have hrefBound (v : TangentSpace Geometry.Neck.CylinderModel y) :
      Real.sqrt (gRef.inner y (ricciSharp gRef y v) (ricciSharp gRef y v)) ≤
        (1 / 2) * Real.sqrt (gRef.inner y v v) := by
    have hh := DifferentialGeometry.Geometry.Neck.sqrt_inner_ricciSharp_cylinderReferenceMetric_le
      hr.2 (y : Cylinder) v
    rw [← hcyl] at hh
    change Real.sqrt ((nk.cylinder.metric r).inner (y : Cylinder) (ricciSharp gRef y v)
        (ricciSharp gRef y v)) ≤ (1 / 2) * Real.sqrt ((nk.cylinder.metric r).inner
          (y : Cylinder) v v)
    rw [hrefSharp]
    exact hh
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  have htrace : |metricScalarAt G y - metricScalarAt gRef y| ≤ 2400 * eps := by
    have h := abs_scalar_curvature_sub_le_of_small_metric_derivatives
      G gRef y eps (by linarith only [heps0, heps1]) hclose (1 / 2) hrefBound
    rw [hdim] at h
    push_cast at h
    have hden : 0 < 1 - eps := by linarith only [heps0, heps1]
    have hle : (3 : ℝ) * ((240 * 3 * eps + eps * (1 / 2)) / (1 - eps)) ≤ 2400 * eps := by
      rw [← mul_div_assoc, div_le_iff₀ hden]
      have hsq : eps * eps ≤ eps * (1 / 11) :=
        mul_le_mul_of_nonneg_left heps1.le heps0.le
      have hsq2400 : 2400 * (eps * eps) ≤ 2400 * (eps * (1 / 11)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hconst : 2400 * (eps * (1 / 11)) ≤ (477 / 2) * eps := by
        rw [show 2400 * (eps * (1 / 11)) = (2400 / 11) * eps by ring]
        nlinarith [heps0]
      linarith only [hsq2400, hconst]
    exact h.trans hle
  have hGscalar : metricScalarAt G y = Q⁻¹ * S.scalar (t + r / Q) (nk.map z) := by
    dsimp only [G]
    rw [metricScalarAt_localPull]
    change metricScalarAt (scaleMetric Q hQ (S.metric (parabolicTime t Q r)))
      (nk.map z) = _
    rw [metricScalarAt_scaleMetric]
    rfl
  have hRscalar : metricScalarAt gRef y = (1 - r)⁻¹ := by
    dsimp only [gRef]
    rw [RicciRestriction.metricScalarAt_restrictOpen, hcyl]
    exact Geometry.Neck.cylinderReferenceMetric_scalar r hr.2 _
  rw [hGscalar, hRscalar] at htrace
  change |Q⁻¹ * S.scalar (t + r / Q) (nk.map z) - (1 - r)⁻¹| ≤ 2400 * eps
  exact htrace

theorem strongNeck_scalar_le (nk : StrongNeck S D eps x t) {z : Cylinder}
    (hz : z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) {v : ℝ}
    (hv : v ∈ Icc (t - (S.scalar t x)⁻¹) t) :
    S.scalar v (nk.map z) ≤ (1 + 2400 * eps) * S.scalar t x := by
  have hQ : 0 < S.scalar t x := nk.Q_pos
  set Q := S.scalar t x with hQdef
  have hr : Q * (v - t) ∈ Icc (-1 : ℝ) 0 := by
    constructor
    · have h1 : t - Q⁻¹ ≤ v := hv.1
      have : -Q⁻¹ ≤ v - t := by linarith
      have := mul_le_mul_of_nonneg_left this hQ.le
      rwa [mul_neg, mul_inv_cancel₀ hQ.ne'] at this
    · exact mul_nonpos_of_nonneg_of_nonpos hQ.le (by linarith [hv.2])
  have hmain := strongNeck_scalar_sub_le nk hr z hz
  have htv : t + Q * (v - t) / Q = v := by field_simp; ring
  rw [← hQdef, htv] at hmain
  have hle1 : (1 - Q * (v - t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hr.2])
  have hab := (abs_le.mp hmain).2
  have hQinv : Q⁻¹ * S.scalar v (nk.map z) ≤ 1 + 2400 * eps := by linarith
  have := mul_le_mul_of_nonneg_left hQinv hQ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul, mul_comm] at this

end NeckScalar

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem C1_neck_region (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (s : RegularSlice F.observation) (x : s.stage.Carrier),
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∀ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
        (a : Icc (0 : ℝ) s.history.horizon)
        (E : RegularOpenBackwardTraceWithCrossings s.history (s.history.activeStage a) U)
        (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
        (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ →
        (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
          S.metric v =
            localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
              (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                (Fin.le_last _))
              (E.atStage_isLocalDiffeomorph _ _ _)) →
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
            (sub_le_self _ (inv_nonneg.mpr
              (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) →
        S.metric s.time = s.metric.restrictOpen U →
        StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
            (sub_le_self _ (inv_nonneg.mpr
              (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨x, hxU⟩ s.time →
        ∃ (U' : TopologicalSpace.Opens s.stage.Carrier) (_ : x ∈ U')
          (S' : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U')),
          IsSolutionOn S' (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S'.metric s.time = s.metric.restrictOpen U' ∧
          ∀ v ∈ Icc (s.time - (metricScalarAt s.metric x)⁻¹) s.time, ∀ q : U',
            SectionalBoundedBelowAt (S'.metric v) q
              (-(Phi ((1 + 2400 * Hp.epsilon) * metricScalarAt s.metric x) /
                metricScalarAt s.metric x * metricScalarAt s.metric x)) := by
  obtain ⟨Phi, hPhi, hpin⟩ := pinch_on_trace Hp
  refine ⟨Phi, hPhi, fun s x hR U hxU a E S ha hbind hS hterm nk => ?_⟩
  have hRx : 0 < metricScalarAt s.metric x :=
    lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR
  have hQ : S.scalar s.time ⟨x, hxU⟩ = metricScalarAt s.metric x := by
    change metricScalarAt (S.metric s.time) ⟨x, hxU⟩ = _
    rw [hterm, RicciRestriction.metricScalarAt_restrictOpen]
  let O : Set Cylinder := univ ×ˢ Ioo (-Hp.epsilon⁻¹) Hp.epsilon⁻¹
  have hOo : IsOpen O := isOpen_univ.prod isOpen_Ioo
  let V : Set U := nk.map '' O
  have hVo : IsOpen V := nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source hOo nk.domain
  let U' : TopologicalSpace.Opens s.stage.Carrier :=
    ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtype_val V hVo⟩
  have hU'U : U' ≤ U := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hε : 0 < Hp.epsilon⁻¹ := inv_pos.mpr nk.eps_pos
  have hxU' : x ∈ U' :=
    ⟨⟨x, hxU⟩, ⟨(nk.center, 0), ⟨mem_univ _, neg_lt_zero.mpr hε, hε⟩, nk.center_eq⟩, rfl⟩
  let ι : U' → U := TopologicalSpace.Opens.inclusion hU'U
  have hι : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ι := fun y =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun z : U' => hU'U z.property)
      (isLocalDiffeomorph_subtype_val U' y)
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  refine ⟨U', hxU', S.localPullback ι hι, hS.localPullback ι hι, ?_, ?_⟩
  · rw [SolutionBasic.SolutionFamily.localPullback_metric, hterm,
      ← localPullMetric_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.metric U,
      localPullMetric_comp]
    exact localPullMetric_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.metric U'
  · intro v hv q
    rw [SolutionBasic.SolutionFamily.localPullback_metric]
    apply Naturality.Pullback.sectionalBoundedBelowAt_localPull
    obtain ⟨w, ⟨z, hz, rfl⟩, hwq⟩ := q.2
    have hιq : ι q = nk.map z := Subtype.ext hwq.symm
    rw [hιq]
    have h0 : 0 ≤ v := by
      have := a.2.1
      rw [ha] at this
      exact this.trans hv.1
    have hvh : v ≤ s.history.horizon := hv.2.trans (sliceTop s).2.2
    let v' : Icc (0 : ℝ) s.history.horizon := ⟨v, h0, hvh⟩
    have hav : a ≤ v' := by
      change (a : ℝ) ≤ v
      rw [ha]
      exact hv.1
    have hscal : metricScalarAt (S.metric v) (nk.map z) ≤
        (1 + 2400 * Hp.epsilon) * metricScalarAt s.metric x := by
      have hv' : v ∈ Icc (s.time - (S.scalar s.time ⟨x, hxU⟩)⁻¹) s.time := by
        rw [hQ]
        exact hv
      have := strongNeck_scalar_le nk hz hv'
      rw [hQ] at this
      exact this
    exact (hpin s U a E S hbind v' hav (nk.map z)).mono
      (DifferentialGeometry.Analysis.AdmissiblePinchingFunction.neg_mul_div_mul_le_neg hPhi hRx hscal)

theorem hC1 (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hStrong2 : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (a : Icc (0 : ℝ) s.history.horizon)
            (E : RegularOpenBackwardTraceWithCrossings s.history (s.history.activeStage a) U)
            (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
            (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ ∧
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧
            (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
              S.metric v =
                localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
                  (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                    (Fin.le_last _))
                  (E.atStage_isLocalDiffeomorph _ _ _)) ∧
            S.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨x, hxU⟩ s.time))
    (hCapEx : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      1 / 4 ≤ ρ →
      ∀ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f →
      ∀ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          ((∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ)) ∧
          (∀ r : ℝ, r < ρ → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) →
      ∀ γ : ℝ → LM, (γ 0 = x₀ ∧
          (∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
            riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
          Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] ρ) atTop) →
      ∀ᶠ t in 𝓝[<] ρ, ∀ᶠ k in atTop,
        ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s (f k)).metric Hp.epsilon Hp.C1 Hp.C2 (φ k (γ t)),
          W.capTubeHasNeckChart Hp.epsilon →
            ∃ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk) :
    ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      1 / 4 ≤ ρ →
      ∀ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f →
      ∀ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          ((∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ)) ∧
          (∀ r : ℝ, r < ρ → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) →
      ∀ γ : ℝ → LM, (γ 0 = x₀ ∧
          (∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
            riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
          Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] ρ) atTop) →
      ∀ (CM : Type u) (_ : TopologicalSpace CM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace CM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ CM) (gC : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel CM) (c₀ : CM) (ψ : ℕ → CM → LM),
        (∀ x : CM, SectionalBoundedBelowAt gC x 0) → 0 < metricScalarAt gC c₀ →
        (∀ j, ψ j c₀ = γ (ρ - (2 : ℝ)⁻¹ ^ j)) →
      (∃ (f₂ : ℕ → ℕ), StrictMono f₂ ∧ ∃ (p : ∀ k, (s (f (f₂ k))).stage.Carrier) (η : ℕ → ℝ),
        Tendsto η atTop (𝓝 0) ∧
        (∃ Rinf : ℝ, 0 < Rinf ∧ Tendsto (fun k => metricScalarAt (s (f (f₂ k))).metric (p k) /
          metricScalarAt (s (f (f₂ k))).metric (y (f (f₂ k)))) atTop (𝓝 Rinf)) ∧
        ∀ k, ∃ hRp : 0 < metricScalarAt (s (f (f₂ k))).metric (p k),
          ∃ (U : TopologicalSpace.Opens (s (f (f₂ k))).stage.Carrier) (_ : p k ∈ U)
            (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed ((s (f (f₂ k))).time -
                (metricScalarAt (s (f (f₂ k))).metric (p k))⁻¹) (s (f (f₂ k))).time
                (sub_le_self _ (inv_nonneg.mpr hRp.le))) ∧ S.metric (s (f (f₂ k))).time = (s (f (f₂ k))).metric.restrictOpen U ∧
            ∀ v ∈ Icc ((s (f (f₂ k))).time - (metricScalarAt (s (f (f₂ k))).metric (p k))⁻¹)
                (s (f (f₂ k))).time, ∀ q : U,
              SectionalBoundedBelowAt (S.metric v) q
                (-(η k * metricScalarAt (s (f (f₂ k))).metric (p k)))) := by
  obtain ⟨Phi, hPhi, hneck⟩ := C1_neck_region Hp
  obtain ⟨T, hT⟩ := hStrong2
  intro A hA s y ρ h1 h2 h3 h5 h6 h9 h11 LM i1 i2 i3 i4 i5 gL x₀ f hf φ hL γ hγ
    CM j1 j2 j3 gC c₀ ψ _hC0 _hCpos _hψ0
  have hcap := hCapEx A hA s y ρ h1 h2 h3 h5 h6 h9 h11 LM i1 i2 i3 i4 i5 gL x₀ f hf φ hL γ hγ
  have hev4 : ∀ᶠ t in 𝓝[<] ρ, (4 : ℝ) ≤ metricScalarAt gL (γ t) :=
    hγ.2.2.eventually_ge_atTop 4
  obtain ⟨t, ht4, htcap⟩ := (hev4.and hcap).exists
  have hratio : Tendsto (fun k => metricScalarAt (s (f k)).metric (φ k (γ t)) /
      metricScalarAt (s (f k)).metric (y (f k))) atTop (𝓝 (metricScalarAt gL (γ t))) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    filter_upwards [hL.2.2.2.2.1 {γ t} isCompact_singleton e he] with k hk
    rw [Real.dist_eq]
    exact (hk (γ t) rfl).1
  have hfT := h1.comp hf.tendsto_atTop
  have hfy := h3.comp hf.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hfT.eventually_ge_atTop T).and
    ((hfy.eventually_gt_atTop 0).and
      ((hratio.eventually (lt_mem_nhds (by linarith : (2 : ℝ) < metricScalarAt gL (γ t)))).and
        htcap)))
  have hpos : ∀ k, 0 < metricScalarAt (s (f (k + N))).metric (y (f (k + N))) := fun k =>
    (hN (k + N) (Nat.le_add_left N k)).2.1
  have hRpk : ∀ k, 2 * metricScalarAt (s (f (k + N))).metric (y (f (k + N))) <
      metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t)) := fun k =>
    (lt_div_iff₀ (hpos k)).mp (hN (k + N) (Nat.le_add_left N k)).2.2.1
  have hratioN := hratio.comp (tendsto_add_atTop_nat N)
  have hRtop : Tendsto (fun k => metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t)))
      atTop atTop := by
    have hprod := Tendsto.pos_mul_atTop (by linarith : (0 : ℝ) < metricScalarAt gL (γ t))
      hratioN (hfy.comp (tendsto_add_atTop_nat N))
    refine hprod.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ (hpos k).ne']
  have hΛ : (0 : ℝ) < 1 + 2400 * Hp.epsilon := by linarith [Hp.epsilon_pos]
  refine ⟨fun k => k + N, fun a b hab => Nat.add_lt_add_right hab N,
    fun k => φ (k + N) (γ t),
    fun k => Phi ((1 + 2400 * Hp.epsilon) *
        metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t))) /
      metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t)),
    (DifferentialGeometry.Analysis.AdmissiblePinchingFunction.tendsto_comp_mul_div_zero hPhi hΛ).comp hRtop,
    ⟨metricScalarAt gL (γ t), by linarith, hratioN⟩, fun k => ?_⟩
  have hRp : 0 < metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t)) :=
    lt_trans (by linarith [hpos k]) (hRpk k)
  have hR : (Hp.parameters.neckRadius (s (f (k + N))).time ^ 2)⁻¹ <
      metricScalarAt (s (f (k + N))).metric (φ (k + N) (γ t)) :=
    lt_of_le_of_lt (h2 (f (k + N))) (by linarith [hpos k, hRpk k])
  obtain ⟨W, hchart, hnb⟩ := hT (s (f (k + N))) (hN (k + N) (Nat.le_add_left N k)).1 _ hR
  obtain ⟨nk0, hnk0⟩ := (hN (k + N) (Nat.le_add_left N k)).2.2.2 W hchart
  obtain ⟨U, hxU, a, E, S, ha, hS, hbind, hterm, ⟨nkS⟩⟩ := hnb nk0 hnk0
  obtain ⟨U', hxU', S', hS', hterm', hsec⟩ :=
    hneck (s (f (k + N))) _ hR U hxU a E S ha hbind hS hterm nkS
  exact ⟨hRp, U', hxU', S', hS', hterm', hsec⟩

end DifferentialGeometry.RicciFlow.LongTime
