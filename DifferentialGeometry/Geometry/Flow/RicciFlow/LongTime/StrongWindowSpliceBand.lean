module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowCommon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSplicePost
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpliceSurvivorExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Convergence

universe u

private local instance s16j_opensSigmaB {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) M] [SigmaCompactSpace M] (U : Opens M) :
    SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel U.isOpen)

section Window

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem window_ne_cap_of_transitionEnd_lt_norm (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) {x : Neck.StaticCap.standardCapWindow D}
    (hx : Neck.transitionEnd < ‖x.val‖) (z : Topology.Manifold.ThreeBall) :
    S.witness.window x ≠ S.witness.cap z := by
  intro hz
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan
  obtain ⟨x', hx', hw⟩ := hcap z
  have h1 : S.window x' = S.window x := by
    rw [hw]
    change S.inclusion (S.witness.cap z) = S.inclusion (S.witness.window x)
    rw [hz]
  have h2 := S.window_smooth.isEmbedding.injective h1
  rw [h2] at hx'
  linarith

private def s16j_dir (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ≠ 0) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem s16j_window_radial (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) (hcoord : S.witness.HasRadialCoordinates)
    {x : Neck.StaticCap.standardCapWindow D} (hx : Neck.transitionEnd < ‖x.val‖) :
    ∃ (hx0 : x.val ≠ 0) (hc : 0 ≤ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL ∧ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL < S.delta⁻¹),
      S.witness.window x =
        S.witness.retained ⟨(s16j_dir x.val hx0, ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL), hc⟩ := by
  have hL : DifferentialGeometry.Geometry.Neck.standardCapL = Neck.transitionEnd := DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd
  have hTpos := Neck.transitionEnd_pos
  have hx0 : x.val ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hxD : ‖x.val‖ < D + 1 := x.2
  have hlt : ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL < S.delta⁻¹ := by
    by_contra hge
    push Not at hge
    rcases (S.witness.cover ▸ mem_univ (S.witness.window x) :
        S.witness.window x ∈ range S.witness.retained ∪ range S.witness.cap) with ⟨c, hc⟩ | ⟨z, hz⟩
    · have hc2 : c.1.2 < S.delta⁻¹ := c.2.2
      have hmem : (DifferentialGeometry.Geometry.Neck.standardCapL + c.1.2) • (c.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D := by
        change ‖(DifferentialGeometry.Geometry.Neck.standardCapL + c.1.2) • (c.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D + 1
        rw [norm_smul_of_nonneg (by linarith [c.2.1]), norm_eq_of_mem_sphere, mul_one]
        linarith
      have h := hcoord.2 c hmem
      have heq : S.window ⟨_, hmem⟩ = S.window x := by
        change S.inclusion (S.witness.window _) = S.inclusion (S.witness.window x)
        rw [h, hc]
      have hxx := congrArg (fun w : Neck.StaticCap.standardCapWindow D => ‖w.val‖)
        (S.window_smooth.isEmbedding.injective heq)
      simp only at hxx
      rw [norm_smul_of_nonneg (by linarith [c.2.1]), norm_eq_of_mem_sphere, mul_one] at hxx
      linarith
    · exact absurd hz.symm (window_ne_cap_of_transitionEnd_lt_norm S hcan hx z)
  have hc : 0 ≤ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL ∧ ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL < S.delta⁻¹ :=
    ⟨by linarith, hlt⟩
  refine ⟨hx0, hc, ?_⟩
  have hxeq : (DifferentialGeometry.Geometry.Neck.standardCapL + (‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL)) • ((s16j_dir x.val hx0 : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = x.val := by
    change (DifferentialGeometry.Geometry.Neck.standardCapL + (‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL)) • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, show DifferentialGeometry.Geometry.Neck.standardCapL + (‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL) = ‖x.val‖ by ring,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  have hmem : (DifferentialGeometry.Geometry.Neck.standardCapL + (‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL)) •
      ((s16j_dir x.val hx0 : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D := by
    rw [hxeq]
    exact x.2
  have h := hcoord.2 ⟨(s16j_dir x.val hx0, ‖x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL), hc⟩ hmem
  have hx' : (⟨_, hmem⟩ : Neck.StaticCap.standardCapWindow D) = x := Subtype.ext hxeq
  rw [hx'] at h
  exact h

end Window

private theorem s16j_vec_aux (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (a c σ : ℝ) (y z : Neck.StaticCap.NeckCylinder)
    (hz : z = (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e.symm y.1, -(σ * c) + σ * y.2)) :
    (a + z.2) • e (z.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (a + σ * (y.2 - c)) • (y.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  subst hz
  rw [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  ring

section PullCongr

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private theorem s16j_localPull_congr (g : SmoothRiemannianMetric J N) {Φ Φ' : M → N}
    (h : Φ = Φ') (hΦ : IsLocalDiffeomorph I J ∞ Φ) (hΦ' : IsLocalDiffeomorph I J ∞ Φ') :
    localPullMetric g Φ hΦ = localPullMetric g Φ' hΦ' := by
  subst h
  rfl

end PullCongr

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.splicePost_band_points {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
    {records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p} {k : Fin (H.eventCount + 1)}
    {y : (H.stage k).Carrier} {t Dw θw : ℝ} (d : H.WindowDatum records k y t Dw θw)
    {L Dc s : ℝ} (hL : 0 ≤ L) (hcan : ((records d.j).static d.b).hasCanonicalWindow)
    (hcoord : ((records d.j).static d.b).witness.HasRadialCoordinates)
    (hxbig : DifferentialGeometry.Geometry.Neck.standardCapL + L + 2 + 1 ≤ ‖d.x.val‖) (hfit : ‖d.x.val‖ + L + 1 ≤ Dc + 1)
    (hmod : ‖d.x.val‖ + L + 1 ≤ p.modelRadius + 1)
    {G : (H.stage k).IncomingSlab (H.time k) s}
    (Ξ : Neck.StaticCap.standardCapWindow Dc → H.toHistory.backwardSurvivorIncomingDomain d.j.succ k d.hl G)
    (hle : Neck.StaticCap.standardCapWindow Dc ≤ Neck.StaticCap.standardCapWindow p.modelRadius)
    (hΞwin : ∀ v, H.toHistory.backwardSurvivorMap d.j.succ k d.hl d.j.succ le_rfl d.hl (Ξ v).val =
      ((records d.j).static d.b).window (Opens.inclusion hle v))
    {θ : ℝ} {D : Surgery.Topology.IncomingBackwardNeckDeep H.toHistory d.j ((records d.j).neck d.b.1.1)
      ((records d.j).nominalRadius ⟨d.b.1.1⟩) θ}
    (Sv : H.toHistory.SpliceSurvivor D k d.hl) (u : Sv.U)
    (ys : Neck.StaticCap.neckBuffer ((records d.j).static d.b).delta)
    (hys : 0 < ys.1.2 ∧ ys.1.2 < (((records d.j).static d.b).delta)⁻¹)
    (hwin : ((records d.j).static d.b).witness.window d.x =
      ((records d.j).static d.b).witness.retained ⟨ys.1, hys.1.le, hys.2⟩)
    (hu : u.1 = ⟨(ys.1.1, (if d.b.1.2 then 1 else -1) * (1 + ys.1.2)),
      (records d.j).recenter_in_buffer d.b ys⟩)
    (w' : Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1)) (hw' : |w'.1.2 - u.1.1.2| < L + 1) :
    ∃ hv : (‖d.x.val‖ + (if d.b.1.2 then 1 else -1) * (w'.1.2 - u.1.1.2)) • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈
        Neck.StaticCap.standardCapWindow Dc,
      ∃ hw' : w' ∈ Sv.U, (Sv.Ψ ⟨w', hw'⟩).val = (Ξ ⟨_, hv⟩).val.val := by
  have hTE := Neck.transitionEnd_pos
  have hLcap : DifferentialGeometry.Geometry.Neck.standardCapL = Neck.transitionEnd := DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, (if d.b.1.2 then (1 : ℝ) else -1) = σ := ⟨_, rfl⟩
  have hσ2 : σ ^ 2 = 1 := by rw [← hσdef]; split_ifs <;> norm_num
  have hσabs : |σ| = 1 := by rw [← hσdef]; split_ifs <;> norm_num
  have hxT : Neck.transitionEnd < ‖d.x.val‖ := by
    linarith only [hxbig, hL, hLcap]
  obtain ⟨hx0, hc0, hwx0⟩ := s16j_window_radial _ hcan hcoord hxT
  have hys1 : ys.1 = (s16j_dir d.x.val hx0, ‖d.x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL) := by
    obtain ⟨-, hemb⟩ := ((records d.j).static d.b).witness.retained_smooth
    exact congrArg Subtype.val (hemb.injective (hwin.symm.trans hwx0))
  have hu2 : u.1.1.2 = σ * (1 + (‖d.x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL)) := by
    have h := congrArg (fun v : Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1) => v.1.2) hu
    simp only at h
    rw [h, hσdef, hys1]
  rw [hσdef]
  set ρ := ‖d.x.val‖ + σ * (w'.1.2 - u.1.1.2) with hρ
  have hρb : |σ * (w'.1.2 - u.1.1.2)| < L + 1 := by rw [abs_mul, hσabs, one_mul]; exact hw'
  have hρlo : ‖d.x.val‖ - (L + 1) < ρ := by
    have := neg_abs_le (σ * (w'.1.2 - u.1.1.2))
    linarith
  have hρhi : ρ < ‖d.x.val‖ + (L + 1) := by
    have := le_abs_self (σ * (w'.1.2 - u.1.1.2))
    linarith
  have hnorm : ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = ρ := by
    rw [norm_smul_of_nonneg (by linarith only [hρlo, hxbig, hLcap, hTE]),
      norm_eq_of_mem_sphere, mul_one]
  have hv : ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow Dc := by
    change ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < Dc + 1
    rw [hnorm]
    linarith only [hρhi, hfit]
  have hvm : ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow p.modelRadius := by
    change ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < p.modelRadius + 1
    rw [hnorm]
    linarith only [hρhi, hmod]
  have hvT : Neck.transitionEnd <
      ‖(⟨_, hvm⟩ : Neck.StaticCap.standardCapWindow p.modelRadius).val‖ := by
    change _ < ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖
    rw [hnorm]
    linarith only [hρlo, hxbig, hLcap]
  obtain ⟨hv0, hcv, hwv⟩ := s16j_window_radial _ hcan hcoord hvT
  have hdir : s16j_dir (ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) hv0 = w'.1.1 := by
    apply Subtype.ext
    change ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖⁻¹ • (ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) = w'.1.1
    rw [hnorm, smul_smul,
      inv_mul_cancel₀ (by linarith only [hρlo, hxbig, hLcap, hTE] : ρ ≠ 0), one_smul]
  have hz2 : ‖ρ • (w'.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ - DifferentialGeometry.Geometry.Neck.standardCapL = σ * w'.1.2 - 1 := by
    rw [hnorm, hρ, hu2]
    linear_combination (-(1 + (‖d.x.val‖ - DifferentialGeometry.Geometry.Neck.standardCapL))) * hσ2
  have hcv' : 0 < σ * w'.1.2 - 1 ∧ σ * w'.1.2 - 1 < (((records d.j).static d.b).delta)⁻¹ := by
    rw [← hz2]
    exact ⟨by rw [hnorm]; linarith only [hρlo, hxbig], hcv.2⟩
  let ysb : Neck.StaticCap.neckBuffer ((records d.j).static d.b).delta :=
    ⟨(w'.1.1, σ * w'.1.2 - 1), by constructor <;> linarith only [hcv'.1, hcv'.2]⟩
  have hret : ((records d.j).static d.b).witness.retained ⟨ysb.1, hcv'.1.le, hcv'.2⟩ =
      ((records d.j).static d.b).witness.window ⟨_, hvm⟩ := by
    rw [hwv]
    congr 1
    apply Subtype.ext
    exact Prod.ext hdir.symm hz2.symm
  have hcross0 := Cusp.collar_regularCrossing (records d.j) d.b ysb hcv'
  have hrc := (records d.j).recenter_chart d.b ysb ((records d.j).recenter_in_buffer d.b ysb)
  have hweq : (⟨(ysb.1.1, (if d.b.1.2 then 1 else -1) * (1 + ysb.1.2)),
      (records d.j).recenter_in_buffer d.b ysb⟩ : Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1)) =
        w' := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (if d.b.1.2 then 1 else -1) * (1 + (σ * w'.1.2 - 1)) = w'.1.2
    rw [hσdef]
    linear_combination w'.1.2 * hσ2
  rw [hrc, hweq, hret] at hcross0
  have hcross : (H.toHistory.event d.j).RegularCrossing
      (((records d.j).neck d.b.1.1).chart w').1
      (H.toHistory.backwardSurvivorMap d.j.succ k d.hl d.j.succ le_rfl d.hl
        (Ξ ⟨_, hv⟩).val) := by
    rw [hΞwin ⟨_, hv⟩]
    exact hcross0
  obtain ⟨hw'U, hΨ⟩ := Sv.maximal w' (Ξ ⟨_, hv⟩).val hcross
  exact ⟨hv, hw'U, hΨ⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.splicePost_band_transfer {δ L τ q ε a σ u₂ Dc : ℝ} (r : ℕ) (hq : 0 < q) (hτ1 : τ < 1)
    (hσ2 : σ ^ 2 = 1) (hσabs : |σ| = 1) (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    {U : Opens (Neck.StaticCap.neckBuffer δ)} {Nf N : Type*} [TopologicalSpace Nf] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Nf]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Nf] [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    (Ψ : U → Nf) (hΨ : IsLocalDiffeomorph Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    (ι : Nf → N) (hι : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ι)
    (Ξ : Neck.StaticCap.standardCapWindow Dc → N) (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (gP : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Nf) (gP' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (hpost : localPullMetric gP Ψ hΨ = localPullMetric gP' (ι ∘ Ψ) (isLocalDiffeomorph_comp hι hΨ))
    (f : cylBand L → Neck.StaticCap.standardCapWindow Dc)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (hform : ∀ z, (f z).val = (a + z.val.2) • e z.val.1.val)
    (hcl : ∀ q' ≤ r, ∀ z, metricDerivNorm q'
      (localPullMetric (localPullMetric (scaleMetric q hq gP') Ξ hΞ) f hf)
      ((cylFam τ).restrictOpen (cylBand L))
      ((cylFam τ).restrictOpen (cylBand L)) z ≤ ε)
    (hpt : ∀ w : U, |w.1.1.2 - u₂| < L + 1 →
      ∃ hv : (a + σ * (w.1.1.2 - u₂)) • (w.1.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow Dc,
        ι (Ψ w) = Ξ ⟨_, hv⟩)
    (w : U) (hw : |w.1.1.2 - u₂| < L + 1) (q' : ℕ) (hq' : q' ≤ r) :
    metricDerivNorm q' (localPullMetric (scaleMetric q hq gP) Ψ hΨ)
      (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U)
      (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U) w ≤ ε := by
  have : IsManifold DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := inferInstance
  have : T2Space DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := inferInstance
  have : IsManifold DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ (Neck.StaticCap.neckBuffer δ) := inferInstance
  have : T2Space (Neck.StaticCap.neckBuffer δ) := inferInstance
  have : IsManifold DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ (cylBand L) := inferInstance
  have : T2Space (cylBand L) := inferInstance
  have : IsManifold DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ U := inferInstance
  have : T2Space U := inferInstance
  let W : Opens U := ⟨{w' | |w'.1.1.2 - u₂| < L + 1}, isOpen_lt (continuous_abs.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const)) continuous_const⟩
  have : IsManifold DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ W := inferInstance
  have : T2Space W := inferInstance
  have hwW : w ∈ W := hw
  let J : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel⟯
      DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := cylIso e.symm (-(σ * u₂)) σ hσ2
  have hJapp : ∀ y, J y = (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e.symm y.1, -(σ * u₂) + σ * y.2) := fun y => by
    exact cylIso_apply e.symm (-(σ * u₂)) σ hσ2 y
  have hJiso : localPullMetric (cylFam τ) J J.isLocalDiffeomorph = cylFam τ :=
    localPullMetric_cylFam_cylIso hτ1 e.symm (-(σ * u₂)) σ hσ2
  let ι3 : W → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := fun w' => w'.1.1.1
  have hι3 : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ ι3 :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _)
      (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val U)
        (isLocalDiffeomorph_subtype_val W))
  have hJb : ∀ w' : W, J (ι3 w') ∈ cylBand L := by
    intro w'
    refine ⟨mem_univ _, ?_⟩
    have h : |-(σ * u₂) + σ * (ι3 w').2| < L + 1 := by
      rw [show -(σ * u₂) + σ * (ι3 w').2 = σ * ((ι3 w').2 - u₂) by ring, abs_mul, hσabs, one_mul]
      exact w'.2
    rw [hJapp]
    exact abs_lt.mp h
  have hJι3 : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ (J ∘ ι3) :=
    isLocalDiffeomorph_comp J.isLocalDiffeomorph hι3
  let jW : W → cylBand L := fun w' => ⟨J (ι3 w'), hJb w'⟩
  have hjW : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞ jW :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isLocalDiffeomorph_codRestrict (cylBand L) hJι3 hJb
  have hfun : (ι ∘ Ψ) ∘ (Subtype.val : W → U) = (Ξ ∘ f) ∘ jW := by
    funext w'
    have hmx := hpt w'.1 w'.2
    have hfj : f (jW w') = ⟨_, hmx.fst⟩ :=
      Subtype.ext ((hform (jW w')).trans (s16j_vec_aux _ _ _ _ _ _ (hJapp (ι3 w'))))
    exact hmx.snd.trans (congrArg Ξ hfj.symm)
  have hA : (localPullMetric (scaleMetric q hq gP) Ψ hΨ).restrictOpen W =
      localPullMetric (localPullMetric (localPullMetric (scaleMetric q hq gP') Ξ hΞ) f hf) jW
        hjW := by
    have hscaled : localPullMetric (scaleMetric q hq gP) Ψ hΨ =
        localPullMetric (scaleMetric q hq gP') (ι ∘ Ψ) (isLocalDiffeomorph_comp hι hΨ) := by
      rw [localPullMetric_scaleMetric, hpost, ← localPullMetric_scaleMetric]
    let hleft := isLocalDiffeomorph_comp (isLocalDiffeomorph_comp hι hΨ)
      (isLocalDiffeomorph_subtype_val W)
    let hright := isLocalDiffeomorph_comp (isLocalDiffeomorph_comp hΞ hf) hjW
    calc
      _ = (localPullMetric (scaleMetric q hq gP') (ι ∘ Ψ)
          (isLocalDiffeomorph_comp hι hΨ)).restrictOpen W :=
        congrArg (fun g : SmoothRiemannianMetric Neck.StaticCap.NeckCylinderModel U => g.restrictOpen W) hscaled
      _ = localPullMetric (scaleMetric q hq gP')
          ((ι ∘ Ψ) ∘ (Subtype.val : W → U)) hleft :=
        (localPullMetric_subtype_val _ W).symm.trans
          (localPullMetric_comp _ _ _ (isLocalDiffeomorph_comp hι hΨ)
            (isLocalDiffeomorph_subtype_val W) hleft)
      _ = localPullMetric (scaleMetric q hq gP') ((Ξ ∘ f) ∘ jW) hright :=
        s16j_localPull_congr _ hfun _ _
      _ = _ :=
        (localPullMetric_comp _ _ _ (isLocalDiffeomorph_comp hΞ hf) hjW hright).symm.trans
          (congrArg (fun g => localPullMetric g jW hjW)
            (localPullMetric_comp _ _ _ hΞ hf (isLocalDiffeomorph_comp hΞ hf)).symm)
  have hC : (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U).restrictOpen W =
      localPullMetric ((cylFam τ).restrictOpen (cylBand L)) jW hjW := by
    have r1 : localPullMetric ((cylFam τ).restrictOpen (cylBand L)) jW hjW =
        localPullMetric (cylFam τ) (J ∘ ι3) hJι3 := by
      exact (congrArg (fun g => localPullMetric g jW hjW)
        (localPullMetric_subtype_val (cylFam τ) (cylBand L)).symm).trans
          (localPullMetric_comp (cylFam τ) Subtype.val jW
            (isLocalDiffeomorph_subtype_val (cylBand L)) hjW hJι3)
    have r2 : localPullMetric (cylFam τ) (J ∘ ι3) hJι3 =
        localPullMetric (cylFam τ) ι3 hι3 := by
      exact (localPullMetric_comp (cylFam τ) J ι3 J.isLocalDiffeomorph hι3 hJι3).symm.trans
        (congrArg (fun g => localPullMetric g ι3 hι3) hJiso)
    have r3 : (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U).restrictOpen W =
        localPullMetric (cylFam τ) ι3 hι3 := by
      have hU : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ∞
          ((Subtype.val : Neck.StaticCap.neckBuffer δ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∘
            (Subtype.val : U → Neck.StaticCap.neckBuffer δ)) :=
        isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (Neck.StaticCap.neckBuffer δ))
          (isLocalDiffeomorph_subtype_val U)
      have hbase : ((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U =
          localPullMetric (cylFam τ)
            ((Subtype.val : Neck.StaticCap.neckBuffer δ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∘
              (Subtype.val : U → Neck.StaticCap.neckBuffer δ)) hU :=
        (localPullMetric_subtype_val ((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)) U).symm.trans
          ((congrArg (fun g => localPullMetric g (Subtype.val : U → Neck.StaticCap.neckBuffer δ)
              (isLocalDiffeomorph_subtype_val U))
            (localPullMetric_subtype_val (cylFam τ) (Neck.StaticCap.neckBuffer δ)).symm).trans
              (localPullMetric_comp _ _ _ (isLocalDiffeomorph_subtype_val (Neck.StaticCap.neckBuffer δ))
                (isLocalDiffeomorph_subtype_val U) hU))
      exact (congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel U =>
        g.restrictOpen W) hbase).trans
        ((localPullMetric_subtype_val _ W).symm.trans
          (localPullMetric_comp (cylFam τ)
            ((Subtype.val : Neck.StaticCap.neckBuffer δ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∘ (Subtype.val : U → Neck.StaticCap.neckBuffer δ))
            (Subtype.val : W → U) hU (isLocalDiffeomorph_subtype_val W) hι3))
    exact r3.trans (r2.symm.trans r1.symm)
  have h := DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (localPullMetric (scaleMetric q hq gP) Ψ hΨ)
    (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U)
    (((cylFam τ).restrictOpen (Neck.StaticCap.neckBuffer δ)).restrictOpen U) W q' ⟨w, hwW⟩
  rw [hA, hC, DerivativeNorm.metricDerivNorm_localPullMetric] at h
  have h2 := hcl q' hq' (jW ⟨w, hwW⟩)
  rw [h] at h2
  exact h2

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.LongTime
