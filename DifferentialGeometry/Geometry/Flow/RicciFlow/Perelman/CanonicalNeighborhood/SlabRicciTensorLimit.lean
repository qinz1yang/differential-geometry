module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Analysis.Calculus.Bilinear.Polarization

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

private def mappedMetricQuadraticField (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) (p : ℝ × L.space.M) : ℝ :=
  ((X.term (L.subseq (k i))).S.metric p.1).inner
    (L.maps.partialDiffeomorph (k i) p.2)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) p.2 (V p.2))
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (k i)) p.2 (V p.2))

private theorem mappedMetricQuadraticField_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (k : ℕ → ℕ) (i : ℕ) {K : Set L.space.M}
    (hsource : K ⊆ (L.maps.partialDiffeomorph (k i)).source)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    ContinuousOn (mappedMetricQuadraticField L k V i) (Set.Icc a b ×ˢ K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := ↥(Set.Icc a b ×ˢ K)
  let F := L.maps.partialDiffeomorph (k i)
  have ht : Continuous (fun q : P => (q : ℝ × L.space.M).1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun q : P => (q : ℝ × L.space.M).2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous (fun q : P => F (q : ℝ × L.space.M).2) :=
    F.contMDiffOn_toFun.continuousOn.comp_continuous hx (fun q => hsource q.2.2)
  have hv := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.continuous_mfderiv_apply F (by simp)
    (fun q : P => (TotalSpace.mk' ThreeSpace (q : ℝ × L.space.M).2
      (V (q : ℝ × L.space.M).2) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M))
    (hV.comp_continuous hx (fun q => q.2.2)) (fun q => hsource q.2.2)
  have hev := (X.term (L.subseq (k i))).isSolution.smoothMetric.metricTensor_cont.eval_continuous
    (P := P) (τ := fun q => (q : ℝ × L.space.M).1)
    (b := fun q => F (q : ℝ × L.space.M).2) ht
    (fun q => L.window_subset_carrier hle _ (hsub q.2.1)) hb
    (v := fun _ q => mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))
    (fun _ => hv)
  refine hev.congr (fun q => ?_)
  exact metricTensorField_apply (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term (L.subseq (k i))).S.metric (q : ℝ × L.space.M).1)
    (F (q : ℝ × L.space.M).2)
    (fun _ => mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))

private theorem slabComparison_quadraticField_uniform
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    TendstoUniformlyOn (mappedMetricQuadraticField L k V)
      (fun p => (g p.1).inner p.2 (V p.2) (V p.2)) atTop (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hsrc : ∀ᶠ i in atTop, K ⊆ (L.maps.partialDiffeomorph (k i)).source := by
    filter_upwards [Filter.eventually_ge_atTop m] with i hi
    exact hm (k i) (hi.trans (StrictMono.le_apply hk))
  obtain ⟨i, ⟨hi, ⟨P⟩⟩⟩ :=
    (hsrc.and (hcomp K hK a b hab hsub 0 (1 / 2) (by norm_num))).exists
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (mappedMetricQuadraticField_continuousOn L hle hsub k i hi V hV)
  let C : ℝ := 2 * (|C0| + 1)
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (p : ℝ × L.space.M) (hp : p ∈ Set.Icc a b ×ˢ K) :
      (g p.1).inner p.2 (V p.2) (V p.2) ≤ C := by
    have heq := P.pullback_eq p.1 p.2 hp.2 (fun _ => V p.2)
    change P.pullback p.1 p.2 (fun _ => V p.2) = mappedMetricQuadraticField L k V i p at heq
    have hlo := (P.equivalence p.1 hp.1 p.2 hp.2 (V p.2)).1
    rw [heq] at hlo
    have hupper : mappedMetricQuadraticField L k V i p ≤ C0 :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC0 p hp)
    dsimp only [C]
    linarith only [hlo, hupper, le_abs_self C0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  let eps : ℝ := eta / (2 * C)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hmul : eps * (2 * C) = eta := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hcomp K hK a b hab hsub 0 eps heps] with j hj
  obtain ⟨Q⟩ := hj
  intro p hp
  have heq := Q.pullback_eq p.1 p.2 hp.2 (fun _ => V p.2)
  change Q.pullback p.1 p.2 (fun _ => V p.2) = mappedMetricQuadraticField L k V j p at heq
  obtain ⟨hlo, hhi⟩ := Q.equivalence p.1 hp.1 p.2 hp.2 (V p.2)
  rw [heq] at hlo hhi
  have hbound := mul_le_mul_of_nonneg_left (hC p hp) heps.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith only [hlo, hhi, hbound, hmul, heta]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabMetricTensor_polarization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

theorem slabComparison_metricPair_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V W : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K)
    (hW : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (W x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    ContinuousOn (fun p : ℝ × L.space.M => (g p.1).inner p.2 (V p.2) (W p.2))
      (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hquad (Y : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
      (hY : ContinuousOn
        (fun x => (TotalSpace.mk' ThreeSpace x (Y x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
      ContinuousOn (fun p : ℝ × L.space.M => (g p.1).inner p.2 (Y p.2) (Y p.2))
        (Set.Icc a b ×ˢ K) := by
    have hcont : ∀ᶠ i in atTop,
        ContinuousOn (mappedMetricQuadraticField L k Y i) (Set.Icc a b ×ˢ K) := by
      filter_upwards [Filter.eventually_ge_atTop m] with i hi
      exact mappedMetricQuadraticField_continuousOn L hle hsub k i
        (hm (k i) (hi.trans (StrictMono.le_apply hk))) Y hY
    exact (slabComparison_quadraticField_uniform L hle hk hcomp hab hsub hK Y hY).continuousOn
      hcont.frequently
  have hsum := hquad (fun x => V x + W x) (hV.add_section hW).continuousOn
  exact ((hsum.sub (hquad V hV.continuousOn)).sub (hquad W hW.continuousOn)).div_const 2 |>.congr
    (fun p _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabMetricTensor_polarization ((g p.1).inner p.2) ((g p.1).symm p.2)
      (V p.2) (W p.2))

theorem slabComparison_metricTensor_cont
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (Set.Icc a b)
      (fun t x => metricTensorField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  apply DifferentialGeometry.Geometry.Metric.Family.metricTensorCont_of_chartGram (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g
  intro x0 i j
  let B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0).open_baseSet
  have hgram : ContinuousOn
      (fun p : ℝ × L.space.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) x0 p.2 i j)
      (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    have hi := (chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 i).mono hKB
    have hj := (chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 j).mono hKB
    have hc := slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 i) (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 j) hi hj
    have hcGram : ContinuousOn
        (fun q : ℝ × L.space.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) x0 q.2 i j)
        (Set.Icc a b ×ˢ K) := by
      exact hc
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcGram.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hgram.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.metricTensor_cont
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (Set.Icc (-delta) 0)
      (fun t x => metricTensorField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metricTensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

private def mappedRicciQuadraticField (L : Compactness.Limits.StaticTerminalLimit X depthBound) (k : ℕ → ℕ)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) (i : ℕ) (p : ℝ × L.space.M) : ℝ :=
  mappedRicciCoefficient L k p.2 (V p.2) (V p.2) i p.1

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabRicciTensor_eval_slots
    {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
    [T2Space N] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (x : N)
    (slots : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x slots = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x (slots 0) (slots 1) := by
  have hv : slots = vec2 (slots 0) (slots 1) := by funext i; fin_cases i <;> rfl
  rw [hv, metricRicciAt_apply_eq_ricciTensor]
  rfl

private theorem mappedRicciQuadraticField_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (k : ℕ → ℕ) (i : ℕ) {K : Set L.space.M}
    (hsource : K ⊆ (L.maps.partialDiffeomorph (k i)).source)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContinuousOn (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    ContinuousOn (mappedRicciQuadraticField L k V i) (Set.Icc a b ×ˢ K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := ↥(Set.Icc a b ×ˢ K)
  let F := L.maps.partialDiffeomorph (k i)
  have ht : Continuous (fun q : P => (q : ℝ × L.space.M).1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun q : P => (q : ℝ × L.space.M).2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous (fun q : P => F (q : ℝ × L.space.M).2) :=
    F.contMDiffOn_toFun.continuousOn.comp_continuous hx (fun q => hsource q.2.2)
  have hv := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.continuous_mfderiv_apply F (by simp)
    (fun q : P => (TotalSpace.mk' ThreeSpace (q : ℝ × L.space.M).2
      (V (q : ℝ × L.space.M).2) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M))
    (hV.comp_continuous hx (fun q => q.2.2)) (fun q => hsource q.2.2)
  have hev := (X.term (L.subseq (k i))).isSolution.ricciCont.eval_continuous
    (P := P) (τ := fun q => (q : ℝ × L.space.M).1)
    (b := fun q => F (q : ℝ × L.space.M).2) ht
    (fun q => L.window_subset_carrier hle _ (hsub q.2.1)) hb
    (v := fun _ q => mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (q : ℝ × L.space.M).2 (V (q : ℝ × L.space.M).2))
    (fun _ => hv)
  refine hev.congr (fun q => ?_)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabRicciTensor_eval_slots _ _ _

private theorem slabComparison_ricciQuadraticField_uniform
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    TendstoUniformlyOn (mappedRicciQuadraticField L k V)
      (fun p => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2 (V p.2) (V p.2))
      atTop (Set.Icc a b ×ˢ K) := by
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (slabComparison_metricPair_continuousOn L hle hk hcomp hab hsub hK V V hV hV)
  let C : ℝ := |C0| + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hC (p : ℝ × L.space.M) (hp : p ∈ Set.Icc a b ×ˢ K) :
      (g p.1).inner p.2 (V p.2) (V p.2) ≤ C := by
    have hc := hC0 p hp
    rw [Real.norm_eq_abs] at hc
    exact (le_abs_self _).trans (hc.trans (by dsimp only [C]; linarith [le_abs_self C0]))
  obtain ⟨n, hn⟩ := L.maps.source_subset hK
  let U := sourceOpen (L.maps.partialDiffeomorph n)
  have hKU : K ⊆ (U : Set L.space.M) := hn n le_rfl
  let K0 : Set L.space.M := closure (L.maps.partialDiffeomorph n).source
  have hK0 : IsCompact K0 := L.precompact n
  have hUK0 : (U : Set L.space.M) ⊆ K0 := subset_closure
  obtain ⟨m, hm⟩ := L.maps.source_subset hK0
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
  filter_upwards [hcomp K0 hK0 a b hab hsub 2 eps heps,
    Filter.eventually_ge_atTop m] with i hi hmi
  obtain ⟨P⟩ := hi
  have hU : (U : Set L.space.M) ⊆ (L.maps.partialDiffeomorph (k i)).source :=
    hUK0.trans (hm (k i) (hmi.trans (StrictMono.le_apply hk)))
  intro p hp
  have hb := P.ricciQuadratic_sub_le U hU hUK0 le_rfl heps.le heps1 hsmall hp.1
    ⟨p.2, hKU hp.2⟩ (V p.2)
  change |mappedRicciQuadraticField L k V i p -
      ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2 (V p.2) (V p.2)| ≤
    d * (432 * eps) * (g p.1).inner p.2 (V p.2) (V p.2) at hb
  have hscale : d * (432 * eps) * (g p.1).inner p.2 (V p.2) (V p.2) ≤ A * eps := by
    calc
      _ ≤ d * (432 * eps) * C := mul_le_mul_of_nonneg_left (hC p hp) (by positivity)
      _ = _ := by dsimp only [A]; ring
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (hscale.trans_lt hAe)

theorem slabComparison_ricciPair_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {K : Set L.space.M} (hK : IsCompact K)
    (V W : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
    (hV : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (V x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K)
    (hW : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => (TotalSpace.mk' ThreeSpace x (W x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
    ContinuousOn (fun p : ℝ × L.space.M => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2 (V p.2) (W p.2))
      (Set.Icc a b ×ˢ K) := by
  obtain ⟨m, hm⟩ := L.maps.source_subset hK
  have hquad (Y : ∀ x : L.space.M, TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)
      (hY : ContMDiffOn DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel.prod 𝓘(ℝ, ThreeSpace)) ∞
        (fun x => (TotalSpace.mk' ThreeSpace x (Y x) : TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)) K) :
      ContinuousOn (fun p : ℝ × L.space.M => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2 (Y p.2) (Y p.2))
        (Set.Icc a b ×ˢ K) := by
    have hcont : ∀ᶠ i in atTop,
        ContinuousOn (mappedRicciQuadraticField L k Y i) (Set.Icc a b ×ˢ K) := by
      filter_upwards [Filter.eventually_ge_atTop m] with i hi
      exact mappedRicciQuadraticField_continuousOn L hle hsub k i
        (hm (k i) (hi.trans (StrictMono.le_apply hk))) Y hY.continuousOn
    exact (slabComparison_ricciQuadraticField_uniform L hle hk hcomp hab hsub hK Y hY).continuousOn
      hcont.frequently
  exact DifferentialGeometry.Analysis.continuousOn_bilinear_apply_of_symm
    (B := fun p : ℝ × L.space.M => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2)
    (v := fun p : ℝ × L.space.M => V p.2)
    (w := fun p : ℝ × L.space.M => W p.2)
    (S := Set.Icc a b ×ˢ K)
    (fun p v w => ricciTensor_symm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2 v w)
    (hquad V hV) (hquad W hW)
    (hquad (fun x => V x + W x) (hV.add_section hW))

theorem slabComparison_ricciTensor_cont
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (Set.Icc a b)
      (fun t x => metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x) := by
  let : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x0 => (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0).baseSet)
    (hN := fun x0 => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0))
  intro x0 idx
  let B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0).baseSet
  have hB : IsOpen B := (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0).open_baseSet
  let f : ℝ × L.space.M → ℝ := fun p => metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g p.1) p.2
    (fun q => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 (idx q) p.2)
  have hcompOn : ContinuousOn f (Set.Icc a b ×ˢ B) := by
    intro p hp
    obtain ⟨K, hK, hpK, hKB⟩ := exists_compact_subset hB hp.2
    have hi := (chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 (idx 0)).mono hKB
    have hj := (chartBasisVec_contMDiffOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 (idx 1)).mono hKB
    have hc := slabComparison_ricciPair_continuousOn L hle hk hcomp hab hsub hK
      (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 (idx 0)) (chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x0 (idx 1)) hi hj
    have hcRic : ContinuousOn f (Set.Icc a b ×ˢ K) := by
      refine hc.congr (fun q _ => ?_)
      exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabRicciTensor_eval_slots _ _ _
    have hmem : Set.Icc a b ×ˢ K ∈ 𝓝[Set.Icc a b ×ˢ B] p := by
      have hn : (Set.univ ×ˢ interior K : Set (ℝ × L.space.M)) ∈ 𝓝 p :=
        prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hpK)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hx⟩
      exact ⟨ht, interior_subset hx⟩
    exact (hcRic.continuousWithinAt ⟨hp.1, interior_subset hpK⟩).mono_of_mem_nhdsWithin hmem
  let restrictTime : ↥(Set.Icc a b) × L.space.M → ℝ × L.space.M := fun q => (q.1, q.2)
  have hrestrict : Continuous restrictTime :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hrestrictOn : ContinuousOn restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} := hrestrict.continuousOn
  have hmap : MapsTo restrictTime
      {q : ↥(Set.Icc a b) × L.space.M | q.2 ∈ B} (Set.Icc a b ×ˢ B) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hfinal := hcompOn.comp hrestrictOn hmap
  exact hfinal

theorem IsSlabLimit.ricciTensor_cont
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (Set.Icc (-delta) 0)
      (fun t x => metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x) := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_ricciTensor_cont L hle hk hcomp (by linarith) Set.Subset.rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
