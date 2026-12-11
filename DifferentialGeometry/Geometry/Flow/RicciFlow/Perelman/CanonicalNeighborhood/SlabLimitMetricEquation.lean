module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit

public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivAt_of_uniformly_converging_ricciCoefficients
    {a b t : ℝ} (hat : a < t) (htb : t < b)
    (f r : ℕ → ℝ → ℝ) (g R : ℝ → ℝ)
    (hderiv : ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (f i) (-2 * r i s) (Set.Icc a b) s)
    (hvalue : ∀ s ∈ Set.Icc a b,
      Tendsto (fun i => f i s) atTop (𝓝 (g s)))
    (hric : TendstoUniformlyOn r R atTop (Set.Icc a b)) :
    HasDerivAt g (-2 * R t) t := by
  have hr := Metric.tendstoUniformlyOn_iff.mp hric
  have hunif : ∀ eps : ℝ, 0 < eps → ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      ∀ s ∈ Set.Icc a b, |-2 * r i s - (-2 * R s)| < eps := by
    intro eps heps
    obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.mp (hr (eps / 2) (by positivity))
    refine ⟨i0, fun i hi s hs => ?_⟩
    have hbound := hi0 i hi s hs
    rw [dist_comm, Real.dist_eq] at hbound
    have hfactor : -2 * r i s - (-2 * R s) = -2 * (r i s - R s) := by ring
    rw [hfactor, abs_mul]
    norm_num only [abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    linarith
  have hlimit : HasDerivWithinAt g (-2 * R t) (Set.Icc a b) t := by
    refine DifferentialGeometry.Analysis.hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
      (convex_Icc a b) ⟨hat.le, htb.le⟩
      (f := f) (f' := fun i s => -2 * r i s) (g := g) (h := fun s => -2 * R s)
      hderiv hvalue ?_
    intro eps heps
    obtain ⟨i0, hi0⟩ := hunif eps heps
    exact ⟨i0, fun i hi s hs => by simpa only [Real.norm_eq_abs] using hi0 i hi s hs⟩
  exact hlimit.hasDerivAt (Icc_mem_nhds hat htb)

theorem slabComparison_metric_hasDerivAt
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g)
    {t : ℝ} (ht : t ∈ Set.Ioo (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) t := by
  let a : ℝ := (-delta + t) / 2
  let b : ℝ := t / 2
  have hat : a < t := by dsimp only [a]; linarith [ht.1]
  have htb : t < b := by dsimp only [b]; linarith [ht.2]
  have hleft : -delta < a := by dsimp only [a]; linarith [ht.1]
  have hright : b < 0 := by dsimp only [b]; linarith [ht.2]
  have hab : a ≤ b := (hat.trans htb).le
  have hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0 := by
    intro s hs
    exact ⟨hleft.le.trans hs.1, hs.2.trans hright.le⟩
  have hregular (i : ℕ) : Set.Icc a b ⊆ (X.interval i).regular := by
    intro s hs
    exact L.open_window_subset_regular hle i
      ⟨hleft.trans_le hs.1, hs.2.trans_lt hright⟩
  let f : ℕ → ℝ → ℝ := fun i s =>
    ((X.term (L.subseq (k i))).S.metric s).inner
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w)
  have hderiv : ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (f i) (-2 * mappedRicciCoefficient L k x v w i s)
        (Set.Icc a b) s := by
    refine ⟨0, fun i _ s hs => ?_⟩
    have hd := metricDerivAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (X.term (L.subseq (k i))).S (X.term (L.subseq (k i))).isSolution
      ⟨s, hregular (L.subseq (k i)) hs⟩
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w)
    have hr := metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term (L.subseq (k i))).S.metric s)
      (L.maps.partialDiffeomorph (k i) x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) x w)
    dsimp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd.hasDerivWithinAt
  have hvalue : ∀ s ∈ Set.Icc a b,
      Tendsto (fun i => f i s) atTop (𝓝 ((g s).inner x v w)) := by
    intro s hs
    exact slabComparison_metricCoeff_tendsto L hle hcomp hab hsub x v w hs
  exact _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivAt_of_uniformly_converging_ricciCoefficients hat htb f
    (mappedRicciCoefficient L k x v w) (fun s => (g s).inner x v w)
    (fun s => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g s) x v w) hderiv hvalue
    (slabComparison_ricciCoeff_tendstoUniformlyOn L hle hk hcomp hab hsub x v w)

theorem IsSlabLimit.metric_hasDerivAt
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    {t : ℝ} (ht : t ∈ Set.Ioo (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    HasDerivAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) t := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metric_hasDerivAt L hle hk hcomp ht x v w

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
