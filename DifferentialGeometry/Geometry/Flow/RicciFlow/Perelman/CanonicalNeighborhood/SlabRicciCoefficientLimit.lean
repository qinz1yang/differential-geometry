module

public import DifferentialGeometry.Analysis.LinearAlgebra.QuadraticForm.Polarization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport
public import DifferentialGeometry.Geometry.Curvature.Metric.MetricRicciDifference
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

def mappedMetricQuadratic (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) (t : ℝ) : ℝ :=
  ((X.term (L.subseq (k i))).S.metric t).inner
    (L.maps.partialDiffeomorph (k i) x)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)

private theorem mappedMetricQuadratic_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    {delta a b : ℝ} (hle : delta ≤ depthBound)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) :
    ContinuousOn (mappedMetricQuadratic L k x v i) (Set.Icc a b) := by
  exact ((X.term (L.subseq (k i))).isSolution.smoothMetric.coeff_cont _ _ _).mono
    (hsub.trans (L.window_subset_carrier hle _))

private theorem slabComparison_quadratic_bound
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc a b, (g t).inner x v v ≤ C := by
  obtain ⟨i, ⟨P⟩⟩ :=
    (hcomp {x} isCompact_singleton a b hab hsub 0 (1 / 2) (by norm_num)).exists
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (mappedMetricQuadratic_continuousOn L k hle hsub x v i)
  refine ⟨2 * (|C| + 1), by positivity, ?_⟩
  intro t ht
  have heq := P.pullback_eq t x (Set.mem_singleton x) (fun _ => v)
  change P.pullback t x (fun _ => v) = mappedMetricQuadratic L k x v i t at heq
  have hlo := (P.equivalence t ht x (Set.mem_singleton x) v).1
  rw [heq] at hlo
  have hupper : mappedMetricQuadratic L k x v i t ≤ C :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC t ht)
  nlinarith [le_abs_self C]

theorem slabComparison_metricQuadratic_tendstoUniformlyOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    TendstoUniformlyOn (mappedMetricQuadratic L k x v)
      (fun t => (g t).inner x v v) atTop (Set.Icc a b) := by
  obtain ⟨C, hCpos, hC⟩ := slabComparison_quadratic_bound L hle hcomp hab hsub x v
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := eta / (2 * C)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hmul : eps * (2 * C) = eta := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hcomp {x} isCompact_singleton a b hab hsub 0 eps heps] with i hi
  obtain ⟨P⟩ := hi
  intro t ht
  have heq := P.pullback_eq t x (Set.mem_singleton x) (fun _ => v)
  change P.pullback t x (fun _ => v) = mappedMetricQuadratic L k x v i t at heq
  obtain ⟨hlo, hhi⟩ := P.equivalence t ht x (Set.mem_singleton x) v
  rw [heq] at hlo hhi
  have hbound := mul_le_mul_of_nonneg_left (hC t ht) heps.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem slabComparison_metricCoeff_tendsto
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Tendsto (fun i => ((X.term (L.subseq (k i))).S.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w))
      atTop (𝓝 ((g t).inner x v w)) := by
  have hquad (u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    (slabComparison_metricQuadratic_tendstoUniformlyOn L hle hcomp hab hsub x u).tendsto_at ht
  have hpolar (i : ℕ) : ((X.term (L.subseq (k i))).S.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w) =
        (mappedMetricQuadratic L k x (v + w) i t - mappedMetricQuadratic L k x v i t -
          mappedMetricQuadratic L k x w i t) / 2 := by
    let F := mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x
    let B := ((X.term (L.subseq (k i))).S.metric t).inner
      (L.maps.partialDiffeomorph (k i) x)
    change B (F v) (F w) = (B (F (v + w)) (F (v + w)) - B (F v) (F v) -
      B (F w) (F w)) / 2
    rw [F.map_add]
    exact DifferentialGeometry.Analysis.symmetric_bilinear_polarization B
      (((X.term (L.subseq (k i))).S.metric t).symm (L.maps.partialDiffeomorph (k i) x))
      (F v) (F w)
  have hlimit := DifferentialGeometry.Analysis.symmetric_bilinear_polarization ((g t).inner x) ((g t).symm x) v w
  have h := (((hquad (v + w)).sub (hquad v)).sub (hquad w)).div_const 2
  rw [funext hpolar, hlimit]
  exact h

theorem slabComparison_metricCoeff_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    ContinuousOn (fun t => (g t).inner x v w) (Set.Icc a b) := by
  have hquad (u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
      ContinuousOn (fun t => (g t).inner x u u) (Set.Icc a b) :=
    (slabComparison_metricQuadratic_tendstoUniformlyOn L hle hcomp hab hsub x u).continuousOn
      (Filter.Eventually.of_forall (mappedMetricQuadratic_continuousOn L k hle hsub x u)).frequently
  exact (((hquad (v + w)).sub (hquad v)).sub (hquad w)).div_const 2 |>.congr
    (fun t _ => DifferentialGeometry.Analysis.symmetric_bilinear_polarization ((g t).inner x) ((g t).symm x) v w)

theorem IsSlabLimit.metricCoeff_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    ContinuousOn (fun t => (g t).inner x v w) (Set.Icc (-delta) 0) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metricCoeff_continuousOn L hle hcomp
    (by linarith) Set.Subset.rfl x v w

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u


attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

def mappedRicciCoefficient (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) (t : ℝ) : ℝ :=
  ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term (L.subseq (k i))).S.metric t)
    (L.maps.partialDiffeomorph (k i) x)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w)

theorem slabComparison_ricciQuadratic_tendstoUniformlyOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    TendstoUniformlyOn (mappedRicciCoefficient L k x v v)
      (fun t => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v v) atTop (Set.Icc a b) := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (slabComparison_metricCoeff_continuousOn L hle hcomp hab hsub x v v)
  let C : ℝ := |C0| + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (t : ℝ) (ht : t ∈ Set.Icc a b) : (g t).inner x v v ≤ C := by
    have hc := hC0 t ht
    rw [Real.norm_eq_abs] at hc
    exact (le_abs_self _).trans (hc.trans (by dsimp only [C]; linarith [le_abs_self C0]))
  obtain ⟨n, hn⟩ := L.maps.source_subset (K := {x}) isCompact_singleton
  let U := sourceOpen (L.maps.partialDiffeomorph n)
  have hx : x ∈ U := hn n le_rfl (Set.mem_singleton x)
  let K : Set L.space.M := closure (L.maps.partialDiffeomorph n).source
  have hK : IsCompact K := L.precompact n
  have hUK : (U : Set L.space.M) ⊆ K := subset_closure
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  let d : ℝ := Module.finrank ℝ ThreeSpace
  let A : ℝ := d * 432 * C
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := min 1 (min (1 / (2 * (d + 1))) (eta / (A + 1)))
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := min_le_left _ _
  have hsmall : d * eps ≤ 1 / 2 := by
    have ht : eps ≤ 1 / (2 * (d + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).mp ht
    nlinarith [heps.le]
  have hAe : A * eps < eta := by
    have ht : eps ≤ eta / (A + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < A + 1)).mp ht
    nlinarith
  filter_upwards [hcomp K hK a b hab hsub 2 eps heps,
    Filter.eventually_ge_atTop m] with i hi hmi
  obtain ⟨P⟩ := hi
  have hU : (U : Set L.space.M) ⊆ (L.maps.partialDiffeomorph (k i)).source :=
    hUK.trans (hm (k i) (hmi.trans (StrictMono.le_apply hk)))
  intro t ht
  have hb := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.ricciQuadratic_sub_le P U hU hUK le_rfl heps.le heps1 hsmall ht ⟨x, hx⟩ v
  change |mappedRicciCoefficient L k x v v i t - ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v v| ≤
    d * (432 * eps) * (g t).inner x v v at hb
  have hscale : d * (432 * eps) * (g t).inner x v v ≤ A * eps := by
    calc
      _ ≤ d * (432 * eps) * C :=
        mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
      _ = _ := by dsimp only [A]; ring
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (hscale.trans_lt hAe)

private theorem mappedRicciCoefficient_polarization
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) (t : ℝ) :
    mappedRicciCoefficient L k x v w i t =
      (mappedRicciCoefficient L k x (v + w) (v + w) i t -
        mappedRicciCoefficient L k x v v i t - mappedRicciCoefficient L k x w w i t) / 2 := by
  let F := mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x
  let B := ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term (L.subseq (k i))).S.metric t)
    (L.maps.partialDiffeomorph (k i) x)
  change B (F v) (F w) = (B (F (v + w)) (F (v + w)) - B (F v) (F v) -
    B (F w) (F w)) / 2
  rw [F.map_add]
  exact DifferentialGeometry.Analysis.symmetric_bilinear_polarization B (ricciTensor_symm _ _) (F v) (F w)

theorem slabComparison_ricciCoeff_tendstoUniformlyOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    TendstoUniformlyOn (mappedRicciCoefficient L k x v w)
      (fun t => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) atTop (Set.Icc a b) := by
  have hquad (u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Metric.tendstoUniformlyOn_iff.mp
    (slabComparison_ricciQuadratic_tendstoUniformlyOn L hle hk hcomp hab hsub x u)
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  have he : 0 < eta / 2 := by positivity
  filter_upwards [hquad (v + w) (eta / 2) he, hquad v (eta / 2) he,
    hquad w (eta / 2) he] with i hsum hv hw
  intro t ht
  have hsum' := hsum t ht
  have hv' := hv t ht
  have hw' := hw t ht
  rw [Real.dist_eq] at hsum' hv' hw' ⊢
  rw [mappedRicciCoefficient_polarization,
    DifferentialGeometry.Analysis.symmetric_bilinear_polarization (ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x) (ricciTensor_symm _ _) v w]
  obtain ⟨hsl, hsu⟩ := abs_lt.mp hsum'
  obtain ⟨hvl, hvu⟩ := abs_lt.mp hv'
  obtain ⟨hwl, hwu⟩ := abs_lt.mp hw'
  apply abs_lt.mpr
  constructor <;> linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

section Pullback

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M]

private theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricDerivNorm_eq_jet_of_pullback_inner
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F K times order eps)
    (W : TopologicalSpace.Opens N) (hW : (W : Set N) ⊆ F.source)
    (s : ℝ) (A : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hA : ∀ (z : W) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      A.inner z v w = (g s).inner (F (z : N))
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (z : N) v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (z : N) w))
    (U : TopologicalSpace.Opens N) (hUW : U ≤ W) (hUK : (U : Set N) ⊆ K)
    (a : ℕ) (y : U) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a A ((h s).restrictOpen W) ((h s).restrictOpen W)
        (TopologicalSpace.Opens.inclusion hUW y) =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (P.jet 0 s) (h s) (h s) (y : N) := by
  let _ : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.isOpen)
  have hU : (U : Set N) ⊆ F.source := fun _ hx => hW (hUW hx)
  have hrestrict : A.restrictOpenOfSubset hUW = openPullbackMetric F U hU (g s) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [SmoothRiemannianMetric.restrictSubset_inner, openPullbackMetric_inner]
    exact hA (TopologicalSpace.Opens.inclusion hUW z) v w
  have hnorm := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hUW A
    ((h s).restrictOpen W) ((h s).restrictOpen W) a y
  simp only [hrestrict, SmoothRiemannianMetric.restrictOpen_flat] at hnorm
  exact hnorm.symm.trans (P.openPullback_metricDerivNorm U hU hUK s a y)

end Pullback

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}}

def _root_.DifferentialGeometry.RicciFlow.Compactness.Foundations.FlowSequence.sliceMaps (X : Compactness.Foundations.FlowSequence.{u})
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (t : ℝ) :
    Convergence.PointedRiemannianConvergenceMaps (X.atTime t) { P with metric := g t } f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

private theorem exists_slice_convergence_of_comparison
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (t : ℝ)
    (hcomp : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ eps : ℝ, 0 < eps →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn g
        (fun s => (X.term (f i)).S.metric s) (F.partialDiffeomorph i)
        K (Set.Icc t t) p eps)) :
    ∃ C : Convergence.MetricConvergenceData (X.sliceMaps F g t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData (X.sliceMaps F g t) i := by
  let Ft : Convergence.PointedRiemannianConvergenceMaps (X.atTime t) { P with metric := g t } f :=
    X.sliceMaps F g t
  let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  refine ⟨{ domain := CanonicalMetricCompactness.canonicalSourceData Ft
            converges := ?_ }, fun _ => rfl⟩
  intro K hK p eps heps
  obtain ⟨K', hK', hKU⟩ := exists_compact_superset hK
  let U : TopologicalSpace.Opens P.M := ⟨interior K', isOpen_interior⟩
  have hUK : (U : Set P.M) ⊆ K' := interior_subset
  obtain ⟨m, hm⟩ := F.source_subset hK'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hcomp K' hK' p (eps / 2) (half_pos heps))
  refine ⟨max N m, fun i hi => ?_⟩
  have hmi : m ≤ i := le_trans (le_max_right N m) hi
  let W : TopologicalSpace.Opens P.M :=
    ⟨(F.partialDiffeomorph i).source, (F.partialDiffeomorph i).open_source⟩
  have hUW : U ≤ W := hUK.trans (hm i hmi)
  have hsource : K ⊆ Ft.source i := hKU.trans hUW
  refine ⟨hsource, ?_⟩
  obtain ⟨Q⟩ := hN i (le_trans (le_max_left N m) hi)
  let D : Convergence.MetricSourceData Ft i := CanonicalMetricCompactness.canonicalSourceData Ft i
  let : TopologicalSpace (Convergence.MetricSourceDomain Ft i) := D.topology
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (Convergence.MetricSourceDomain Ft i) := D.charted
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Convergence.MetricSourceDomain Ft i) := D.smooth
  let : T2Space (Convergence.MetricSourceDomain Ft i) := D.t2
  let : SigmaCompactSpace (Convergence.MetricSourceDomain Ft i) := D.sigmaCompact
  change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (Convergence.metricSourceCompactSet Ft i K) p
    D.pullbackMetric D.limitMetric D.referenceMetric < eps
  apply lt_of_le_of_lt
    (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall (Convergence.metricSourceCompactSet Ft i K) p
      D.pullbackMetric D.limitMetric D.referenceMetric (eps / 2) (half_pos heps).le ?_)
    (half_lt_self heps)
  intro a ha y hy
  let yu : U := ⟨(y : P.M), hKU hy⟩
  have hA : ∀ (z : W) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      D.pullbackMetric.inner z v w =
        ((X.term (f i)).S.metric t).inner
          (F.partialDiffeomorph i (z : P.M))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) (z : P.M) v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) (z : P.M) w) := by
    intro z v w
    have hd : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
        (fun y : W => F.partialDiffeomorph i (y : P.M)) z =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) (z : P.M) :=
      DifferentialGeometry.mfderiv_restrict_open (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (F.partialDiffeomorph i) W z
    have hp := D.pullback_inner z v w
    change D.pullbackMetric.inner z v w =
      ((X.term (f i)).S.metric t).inner (F.partialDiffeomorph i (z : P.M))
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
          (fun y : W => F.partialDiffeomorph i (y : P.M)) z v)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
          (fun y : W => F.partialDiffeomorph i (y : P.M)) z w) at hp
    rw [hd] at hp
    exact hp
  have hW : (W : Set P.M) ⊆ (F.partialDiffeomorph i).source :=
    Set.Subset.refl _
  have hnorm :
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a D.pullbackMetric D.limitMetric D.referenceMetric y =
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (Q.jet 0 t) (g t) (g t) (y : P.M) :=
    DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricDerivNorm_eq_jet_of_pullback_inner
      (N := P.M) (M := (X.term (f i)).M) (h := g)
      (g := fun s => (X.term (f i)).S.metric s) (F := F.partialDiffeomorph i)
      Q W hW t D.pullbackMetric hA U hUW hUK a yu
  exact hnorm.le.trans
    (Q.close a 0 (by simpa only [Nat.mul_zero, Nat.add_zero] using ha) t
      ⟨le_rfl, le_rfl⟩ (y : P.M) (hUK (hKU hy)))

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.ConvergesOn.exists_canonical_metric_convergence
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (hconv : Compactness.Limits.ConvergesOn F S D) {t : ℝ} (ht : t ∈ D.carrier) :
    ∃ C : Convergence.MetricConvergenceData (X.sliceMaps F S.metric t),
      ∀ i, C.domain i =
        CanonicalMetricCompactness.canonicalSourceData (X.sliceMaps F S.metric t) i := by
  apply exists_slice_convergence_of_comparison F S.metric t
  intro K hK p eps heps
  have hsub : Set.Icc t t ⊆ D.carrier := by
    intro s hs
    have heq : s = t := le_antisymm hs.2 hs.1
    simpa only [heq] using ht
  exact (hconv K hK t t le_rfl hsub p eps heps).mono fun _ hi => hi.2.2

variable {depthBound : ℝ}

def _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.sliceMaps (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    (k : ℕ → ℕ) (hk : StrictMono k)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M) (t : ℝ) :
    Convergence.PointedRiemannianConvergenceMaps (X.atTime t)
      { L.space with metric := g t } (L.subseq ∘ k) :=
  X.sliceMaps (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps k hk) g t

theorem slabComparison_exists_canonical_metric_convergence
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {k : ℕ → ℕ}
    (hk : StrictMono k) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) {t : ℝ} (ht : t ∈ Set.Icc (-delta) 0) :
    ∃ C : Convergence.MetricConvergenceData (L.sliceMaps k hk g t),
      ∀ i, C.domain i =
        CanonicalMetricCompactness.canonicalSourceData (L.sliceMaps k hk g t) i := by
  apply exists_slice_convergence_of_comparison (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps k hk) g t
  intro K hK p eps heps
  have hsub : Set.Icc t t ⊆ Set.Icc (-delta) 0 := by
    intro s hs
    have heq : s = t := le_antisymm hs.2 hs.1
    simpa only [heq] using ht
  exact hcomp K hK t t le_rfl hsub p eps heps

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
