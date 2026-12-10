module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
public import DifferentialGeometry.Geometry.Metric.Pullback.Isometry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.ScalarDerivative
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology


open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N]

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.localPullOfInjective {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {eps C1 C2 : ℝ} {f : N → M} (hf : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ f) (hinj : Injective f)
    {w : N} (W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (f w)) {R : ℝ} (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f) :
    Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 w :=
  let e := Classical.choose (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  have hspec := Classical.choose_spec (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  hspec.2.1 w ▸ W.pushforward e hspec.2.2 hR hcpt (hspec.1 ▸ hsrc)
    (fun n hn z hz => hspec.1 ▸ hneck n hn z hz)
    (fun c d hc i z hz => hspec.1 ▸ hcap c d hc i z hz)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.localPullOfInjective
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps C1 C2 alpha : ℝ} {f : N → M}
    (hf : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ f) (hinj : Injective f)
    {w : N} {W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (f w)} (hW : W.capTubeHasNeckChart alpha)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f)
    (hchart : ∀ c d, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ range f) :
    (Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.localPullOfInjective hf hinj W hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  have hspec := Classical.choose_spec (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  set e := Classical.choose (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  have hsrc' : riemannianClosedBallOf g (f w) R ⊆ e.source := by rw [hspec.1]; exact hsrc
  exact Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart_cast _
    (hW.pushforward e hspec.2.2 hR hcpt hsrc' _ _
      fun c d hc v nk hnk z hz => by rw [hspec.1]; exact hchart c d hc v nk hnk z hz)

theorem exists_spatialCanonicalWitness_scaleMetric_localPullMetric
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps C1 C2 alpha : ℝ} {f : N → M}
    (hf : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ f) (hinj : Injective f) {c : ℝ} (hc : 0 < c)
    {w : N} (W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (f w)) (hW : W.capTubeHasNeckChart alpha)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f)
    (hchart : ∀ c d, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ range f) :
    ∃ W' : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (scaleMetric c hc (localPullMetric g f hf)) eps C1 C2 w,
      W'.capTubeHasNeckChart alpha :=
  ⟨((Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.localPullOfInjective hf hinj W hR hcpt hsrc hneck hcap).scaleMetric c hc),
    (Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.localPullOfInjective hf hinj hW hR hcpt hsrc hneck hcap hchart).scaleMetric c hc⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_Icc_of_mem_window)

universe u


namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.mem_stageDomain_activeStage_of_le (H : EventData.ObservedHistory.{u}) (v : Icc (0 : ℝ) H.horizon)
    {v' : ℝ} (h1 : H.time (H.activeStage v) ≤ v') (h2 : v' ≤ v) :
    v' ∈ H.stageDomain (H.activeStage v) := by
  have hmem := H.activeStage_mem v
  generalize H.activeStage v = k at h1 hmem ⊢
  cases k using Fin.lastCases with
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] at hmem ⊢
    exact ⟨h1, h2.trans hmem.2⟩
  | cast i =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hmem ⊢
    exact ⟨h1, h2.trans_lt hmem.2⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.abs_derivWithin_scalar_le_of_survivor_maps (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) {R θ q qD C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hqD : q ≤ R * qD)
    {W : TopologicalSpace.Opens (H.stageAt t).Carrier}
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel W}
    (a : Icc (0 : ℝ) H.horizon) (ha : (a : ℝ) = t - θ / R)
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → W →
      (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hp : ∀ s ∈ Icc (-θ) 0, ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      (t : ℝ) + s / R ∈ H.stageDomain j.val →
        h s = scaleMetric R hR
          (localPullMetric (H.stageMetric j.val ((t : ℝ) + s / R)) (f j) (hf j)))
    (hstage : ∀ v : Icc (0 : ℝ) H.horizon, (v : ℝ) < t → H.time (H.activeStage v) < v →
      ∀ p : (H.stageAt v).Carrier, q < metricScalarAt (H.stageMetric (H.activeStage v) v) p →
        |derivWithin (fun v' => metricScalarAt (H.stageMetric (H.activeStage v) v') p)
          (Iic (v : ℝ)) v| ≤ C * metricScalarAt (H.stageMetric (H.activeStage v) v) p ^ 2)
    {s : ℝ} (hs : s ∈ Ioo (-θ) 0)
    (hreg : ∀ hv : (t : ℝ) + s / R ∈ Icc (0 : ℝ) H.horizon,
      H.time (H.activeStage ⟨_, hv⟩) < (t : ℝ) + s / R)
    (z : W) (hz : qD < metricScalarAt (h s) z) :
    |derivWithin (fun s' => metricScalarAt (h s') z) (Iic s) s| ≤
      C * metricScalarAt (h s) z ^ 2 := by
  have hvI := EventData.ObservedHistory.mem_Icc_of_mem_window hR ha
    (⟨hs.1.le, hs.2.le⟩ : s ∈ Icc (-θ) 0)
  let v : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) + s / R, a.2.1.trans hvI.1, hvI.2.trans t.2.2⟩
  have hav : a ≤ v := hvI.1
  have hvt : v ≤ t := hvI.2
  have hvt' : (v : ℝ) < t := by
    change (t : ℝ) + s / R < t
    calc (t : ℝ) + s / R < t + 0 :=
        add_lt_add_of_le_of_lt (le_refl (t : ℝ)) (div_neg_of_neg_of_pos hs.2 hR)
      _ = t := add_zero _
  have hreg' := hreg v.2
  let j : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage v, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hlow : H.time (H.activeStage v) - t < s / R := by
    change H.time (H.activeStage v) < (t : ℝ) + s / R at hreg'
    exact sub_lt_iff_lt_add.mpr (hreg'.trans_eq (add_comm _ _))
  have hlowR : (H.time (H.activeStage v) - t) * R < s := by
    rwa [lt_div_iff₀ hR] at hlow
  have hev : ∀ᶠ s' in 𝓝[Iic s] s, h s' = scaleMetric R hR
      (localPullMetric (H.stageMetric j.val ((t : ℝ) + s' / R)) (f j) (hf j)) := by
    filter_upwards [Ioc_mem_nhdsLE (max_lt hs.1 hlowR)] with s' hs'
    have h1 : -θ < s' := (le_max_left _ _).trans_lt hs'.1
    have h2 : (H.time (H.activeStage v) - t) * R < s' := (le_max_right _ _).trans_lt hs'.1
    refine hp s' ⟨h1.le, hs'.2.trans hs.2.le⟩ j
      (H.mem_stageDomain_activeStage_of_le v ?_ ?_)
    · have : H.time (H.activeStage v) - t < s' / R := by rwa [lt_div_iff₀ hR]
      calc H.time (H.activeStage v) ≤ s' / R + t := (sub_lt_iff_lt_add.mp this).le
        _ = (t : ℝ) + s' / R := add_comm _ _
    · change (t : ℝ) + s' / R ≤ (t : ℝ) + s / R
      exact add_le_add (le_refl (t : ℝ)) (div_le_div_of_nonneg_right hs'.2 hR.le)
  have hs0 := hp s ⟨hs.1.le, hs.2.le⟩ j (H.activeStage_mem v)
  have hRz : metricScalarAt (h s) z =
      R⁻¹ * metricScalarAt (H.stageMetric j.val ((t : ℝ) + s / R)) (f j z) := by
    rw [hs0, metricScalarAt_scaleMetric, metricScalarAt_localPull]
  have hqz : q < metricScalarAt (H.stageMetric (H.activeStage v) v) (f j z) := by
    have h1 : R * qD < R * metricScalarAt (h s) z := mul_lt_mul_of_pos_left hz hR
    rw [hRz, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1
    exact hqD.trans_lt h1
  exact DifferentialGeometry.Geometry.Curvature.abs_derivWithin_scalar_le_of_scaleMetric_localPullMetric (hf j) hR hC hev hs0 z
    (hstage v hvt' hreg' (f j z) hqz)

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds {Ctime : NNReal}
    {qcan : ℝ} {t : Icc (0 : ℝ) H.toHistory.horizon}
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (v : Icc (0 : ℝ) H.toHistory.horizon) (hvt : (v : ℝ) < t)
    (hv : H.toHistory.time (H.toHistory.activeStage v) < v)
    (p : (H.toHistory.stageAt v).Carrier)
    (hq : qcan < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p) :
    |derivWithin (fun v' => metricScalarAt
        (H.toHistory.stageMetric (H.toHistory.activeStage v) v') p) (Iic (v : ℝ)) v| ≤
      Ctime * metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p ^ 2 := by
  have hmono : H.toHistory.activeStage v ≤ H.toHistory.activeStage t :=
    H.toHistory.activeStage_mono (show (v : ℝ) ≤ t from hvt.le)
  have hmem := H.toHistory.activeStage_mem v
  change (H.toHistory.stage (H.toHistory.activeStage v)).Carrier at p
  generalize H.toHistory.activeStage v = k at hmono hv hmem p hq ⊢
  cases k using Fin.lastCases with
  | last =>
    have hlt : H.time (Fin.last H.eventCount) < H.horizon := hv.trans_le v.2.2
    have hkt : H.toHistory.activeStage t = Fin.last H.eventCount :=
      le_antisymm (Fin.le_last _) hmono
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric (Fin.last H.eventCount) v') p =
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).flow.scalar v' p := by
      intro v'
      rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hlt)]
      rfl
    simp only [hval] at hq ⊢
    exact hfinal hlt hkt p v ⟨hv, hvt⟩ hq
  | cast i =>
    have hnext : (v : ℝ) < H.time i.succ := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hmem
      exact hmem.2
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric i.castSucc v') p =
        (H.toHistory.event i).incoming.flow.scalar v' p := by
      intro v'
      rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
      rfl
    simp only [hval] at hq ⊢
    rcases hmono.lt_or_eq with hlt | heq
    · exact hslabs i hlt p v ⟨hv, hnext⟩ hq
    · exact hcurrent i heq p v ⟨hv, hvt⟩ hq

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
