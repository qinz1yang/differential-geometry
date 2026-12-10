module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineComparison

public section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_metric_comparison
    {X : Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {phi : ℕ → ℕ} (Phi : Foundations.PointedCGHMaps X P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : BumpFamily Phi}
    {hsrc : SourceIsSigmaCompact Phi} (htgt : TargetIsSigmaCompact Phi)
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
      (fun t => (X.term (phi (co.φ i))).S.metric t)
      (Phi.map (co.φ i)) K (Icc a b) order eps) := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := co.gInf }
  have hL : IsSolutionOn L (X.D) := co.isSolutionOn (htgt := htgt) Phi hcarrier hregular
  obtain ⟨n, hn⟩ := exists_nat_ge (1 - a)
  have hnb : -(n : ℝ) < 0 := by linarith
  have hslab : Icc (-(n : ℝ) - 1) 0 ⊆ X.D.carrier := by
    rw [hcarrier]
    exact Icc_subset_Iic_self
  have hreg : Ioo (-(n : ℝ) - 1) 0 ⊆ X.D.regular :=
    Ioo_subset_Iio_self.trans hregular
  exact (co.convergenceOn n).eventually_metric_comparison Phi R bf hsrc htgt
    co.strictMono L hL (by linarith : -(n : ℝ) - 1 < -(n : ℝ)) hnb
    hslab hreg hslab hreg Subset.rfl hab
    (fun t ht => ⟨by linarith [ht.1], ht.2.trans hb⟩) K hK order eps heps

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Foundations.PointedFlowData.t2TangentBundle
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_parabolicRescale_fixed_metric_comparison
    {X : Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {phi : ℕ → ℕ} (Phi : Foundations.PointedCGHMaps X P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : BumpFamily Phi}
    {hsrc : SourceIsSigmaCompact Phi} (htgt : TargetIsSigmaCompact Phi)
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : X.D.regular = Iio 0)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hctop : Tendsto c atTop (𝓝 1))
    (T : ℝ) (hT : 0 < T) (K : Set P.M) (hK : IsCompact K)
    (order : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
      (fun s => scaleMetric (c i) (hc i)
        ((X.term (phi (co.φ i))).S.metric (s / c i)))
      (Phi.map (co.φ i)) K (Icc (-T) 0) order eps) := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have hzero : (0 : ℝ) ∈ X.D.carrier := by rw [hcarrier]; exact (le_rfl : (0 : ℝ) ≤ 0)
  let Y : Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := {
    D := Neck.ancientTimeInterval
    term i := curvatureNormalizedFlow (X.term (phi (co.φ i))) hcarrier hregular
      0 (c i) (hc i) hzero (X.term (phi (co.φ i))).basepoint }
  let Psi : Foundations.PointedCGHMaps Y P id := {
    partialDiffeomorph i := Phi.partialDiffeomorph (co.φ i)
    source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
    base_mem i := Phi.base_mem (co.φ i)
    basepoint_map i := Phi.basepoint_map (co.φ i) }
  have hsrc' : SourceIsSigmaCompact Psi := fun i => hsrc (co.φ i)
  have htgt' : TargetIsSigmaCompact Psi := fun i => htgt (co.φ i)
  obtain ⟨bf'⟩ := nonempty_bumpFamily Psi
  let L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := co.gInf }
  have hL : IsSolutionOn L Neck.ancientTimeInterval := by
    have hsol := co.isSolutionOn (htgt := htgt) Phi hcarrier hregular.symm.subset
    apply isSolutionOn_timeRestrict hsol
    · rw [hcarrier]; exact Subset.rfl
    · rw [hregular]; exact Subset.rfl
  have hsourceMetric (i : ℕ) (s : ℝ) : (Y.term i).S.metric s =
      scaleMetric (c i) (hc i) ((X.term (phi (co.φ i))).S.metric (s / c i)) := by
    change scaleMetric (c i) (hc i) ((X.term (phi (co.φ i))).S.metric
      (parabolicTime 0 (c i) s)) = _
    rw [parabolicTime, zero_add]
  have hnorm : ∀ Q : Set P.M, IsCompact Q → ∀ r : ℕ, ∀ eta : ℝ, 0 < eta →
      ∃ N : ℕ, ∀ i ≥ N, ∀ s ∈ Icc (-T) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn Q r (gSeqExt Psi R bf' hsrc' i s) (co.gInf s) R < eta := by
    intro Q hQ r eta heta
    have hconv := co.parabolicRescale_extension_converges (htgt := htgt) Phi hcarrier hregular.symm.subset
      c hc hctop T hT Q hQ r (eta / 2) (by positivity)
    have hold := co.strictMono.tendsto_atTop.eventually
      (Compactness.Fields.eventually_gSeqExt_eq_pullback Phi R bf hsrc Q hQ)
    have hnew := Compactness.Fields.eventually_gSeqExt_eq_pullback Psi R bf' hsrc' Q hQ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv.and (hold.and hnew))
    refine ⟨N, fun i hi s hs => ?_⟩
    obtain ⟨hconv, ⟨U, hU, hQU, _hUsrc, hUeq⟩, V, hV, hQV, _hVsrc, hVeq⟩ := hN i hi
    apply lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall Q r _ _ R
      (eta / 2) (by positivity) ?_) (by linarith)
    intro a ha x hx
    have hlocal : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (gSeqExt Psi R bf' hsrc' i s).inner y v w =
          (scaleMetric (c i) (hc i)
            (gSeqExt Phi R bf hsrc (co.φ i) (s / c i))).inner y v w := by
      filter_upwards [(hU.inter hV).mem_nhds ⟨hQU hx, hQV hx⟩] with y hy
      intro v w
      rw [hVeq s y hy.2 v w, hsourceMetric]
      change (c i) * ((X.term (phi (co.φ i))).S.metric (s / c i)).inner
        (Phi.map (co.φ i) y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map (co.φ i)) y v)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map (co.φ i)) y w) =
          (c i) * (gSeqExt Phi R bf hsrc (co.φ i) (s / c i)).inner y v w
      rw [hUeq (s / c i) y hy.1 v w]
    rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq a _ _ _ R x hlocal]
    exact ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hQ ha _ _ _ hx).trans_lt (hconv s hs)).le
  have hh := Perelman.CanonicalNeighborhood.eventually_metric_comparison_of_extension_convergence Psi R bf' hsrc' htgt'
    L hL (by linarith : -T - 1 < -T) (by linarith : -T < 0)
    (by intro s hs; exact hs.2) (by intro s hs; exact hs.2)
    (by intro s hs; exact hs.2) (by intro s hs; exact hs.2)
    (by linarith : -T < 0) Subset.rfl R hnorm K hK order eps heps
  filter_upwards [hh] with i hi
  have heq : (fun s => (Y.term (id i)).S.metric s) =
      (fun s => scaleMetric (c i) (hc i)
        ((X.term (phi (co.φ i))).S.metric (s / c i))) := funext (hsourceMetric i)
  rw [heq] at hi
  exact hi

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end
