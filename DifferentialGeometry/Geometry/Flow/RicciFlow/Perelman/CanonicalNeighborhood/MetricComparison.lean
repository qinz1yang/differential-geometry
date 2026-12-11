module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapComparisonTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonRestriction
public import DifferentialGeometry.Geometry.Metric.RadialCurvature

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_metric_comparison_of_extension_gram_convergence
    {X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X P phi)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    {u v : ℝ} (huv : u < v) (hJb : Icc u v ⊆ Icc c b)
    (hgram : ∀ (p : P.M) (i j : Fin (Module.finrank ℝ ThreeSpace)), ∀ Q : Set ThreeSpace,
      IsCompact Q → Q ⊆ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc u v, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc n t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.metric t) p i j) y‖ ≤ ε)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
      (fun t => (X.term (phi i)).S.metric t) (Phi.map i) K (Icc u v) order ε) := by
  classical
  let G : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc
  obtain ⟨B, hBzero, hB⟩ := exists_pointed_extension_time_jets_on_closed_window
    Phi R bf hsrc htgt hac hcb hslab hregular
  obtain ⟨C, hCzero, hC⟩ := exists_closedWindow_metric_time_fields L hL
    hac hcb hslab₀ hregular₀
  have hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (Phi.map i x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map i) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map i) x w) := by
    intro Q hQ
    obtain ⟨N, hN⟩ := bf.grow_cover Q hQ
    filter_upwards [Filter.eventually_ge_atTop N] with i hi
    obtain ⟨W, hW, hgrow, hchi⟩ := bf.chi_one i
    refine ⟨W ∩ Phi.source i, hW.inter (Phi.source_open i),
      fun x hx => ⟨hgrow (hN i hi hx), bf.grow_subset i (hN i hi hx)⟩,
      inter_subset_right, ?_⟩
    intro t x hx v w
    have heq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_inner_of_mem Phi R bf hsrc i t x hx.2 v w
    rw [hchi x hx.1, one_smul, sub_self, zero_smul, add_zero] at heq
    exact heq.trans (Compactness.Fields.pointed_srcMetric_inner_eq_pullback Phi hsrc i t x hx.2 v w)
  exact eventually_pointed_metric_comparison_on_strict_closedWindow Phi L hL
    hac hcb hslab hregular hslab₀ hregular₀ G hG B C hBzero hCzero hB
    (fun q t ht x => (hC q t ht x).2) huv hJb hgram K hK order ε hε

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_metric_comparison_of_extension_convergence
    {X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X P phi)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    {u v : ℝ} (huv : u < v) (hJb : Icc u v ⊆ Icc c b)
    (gRef : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc u v,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) K r (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc n t)
          (L.metric t) gRef < ε)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
      (fun t => (X.term (phi i)).S.metric t) (Phi.map i) K (Icc u v) order ε) := by
  apply eventually_metric_comparison_of_extension_gram_convergence Phi R bf hsrc htgt L hL
    hac hcb hslab hregular hslab₀ hregular₀ huv hJb ?_ K hK order ε hε
  intro p i j Q hQ hQt r
  exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.uniform_chartGram_jets_of_metricDerivNormSupOn gRef (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc)
    L.metric (Icc u v) hconv p hQ hQt r i j

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_metric_comparison_of_extension_subsequence_convergence
    {X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X P phi)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    (f : ℕ → ℕ) (hf : StrictMono f)
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    {u v : ℝ} (huv : u < v) (hJb : Icc u v ⊆ Icc c b)
    (gRef : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc u v,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) K r (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc (f n) t)
          (L.metric t) gRef < ε)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
      (fun t => (X.term (phi (f i))).S.metric t) (Phi.map (f i)) K (Icc u v) order ε) := by
  exact eventually_metric_comparison_of_extension_convergence (Phi.compSubseq f hf) R
    (bf.compSubseq Phi f hf) (hsrc.compSubseq Phi f hf) (htgt.compSubseq Phi f hf)
    L hL hac hcb hslab hregular hslab₀ hregular₀ huv hJb gRef hconv K hK order ε hε

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence

open _root_.Bundle Filter Set
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Foundations.PointedFlowData.t2TangentBundle Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem eventually_metric_comparison
    {X : Foundations.PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : Foundations.PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X P phi)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {β ψ : ℝ}
    {D₀ : Analysis.TimeInterval.RealTimeInterval} (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hL : IsSolutionOn L D₀)
    (hconv : BumpMetricConvergence Phi R bf hsrc rho L.metric β ψ)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (hwindow : Icc c b ⊆ Icc β ψ)
    {u v : ℝ} (huv : u ≤ v) (hJb : Icc u v ⊆ Icc c b)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
      (fun t => (X.term (phi (rho i))).S.metric t)
      (Phi.map (rho i)) K (Icc u v) order ε) := by
  have hstrict : ∀ {u v : ℝ}, u < v → Icc u v ⊆ Icc c b →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
        (fun t => (X.term (phi (rho i))).S.metric t)
        (Phi.map (rho i)) K (Icc u v) order ε) := by
    intro u v huv hJb
    apply eventually_metric_comparison_of_extension_subsequence_convergence
      Phi R bf hsrc htgt rho hrho L hL
      hac hcb hslab hregular hslab₀ hregular₀ huv hJb R ?_ K hK order ε hε
    intro Q hQ r eta heta
    obtain ⟨N, hN⟩ := hconv.convergence Q hQ r eta heta
    exact ⟨N, fun n hn t ht => hN n hn t (hwindow (hJb ht))⟩
  rcases lt_or_eq_of_le huv with hlt | rfl
  · exact hstrict hlt hJb
  · filter_upwards [hstrict (u := c) (v := b) hcb Subset.rfl] with i hi
    obtain ⟨C⟩ := hi
    simpa only [Icc_self] using
      (show Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric
        (fun t => (X.term (phi (rho i))).S.metric t)
        (Phi.map (rho i)) K {u} order ε) from
        ⟨C.singleton (hJb (left_mem_Icc.mpr le_rfl))⟩)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence

end

section x_descaf_design_111_25

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

theorem CanonicalAlternative.exists_transport_tolerance_of_metricComparisonOn
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)} (hS : IsSolutionOn S D)
    {alpha eps C a b t rho R margin : ℝ} {x : P} {W : Set P}
    (A : CanonicalAlternative S D eps C x t W)
    (hshape : (∃ Ln, A = CanonicalAlternative.neck Ln) ∨ ∃ Lc deep, A = CanonicalAlternative.cap Lc deep)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (heps : eps ≤ Geometry.Neck.neckModelTolerance alpha)
    (hQ : 0 < S.scalar t x) (hab : a < b) (hwindow : b ≤ t - 2 * (S.scalar t x)⁻¹)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    (V : TopologicalSpace.Opens P) (hVcompact : IsCompact (closure (V : Set P)))
    {K : Set P} (hK : IsCompact K) (hKV : K ⊆ V) (hWK : W ⊆ K)
    (hneck : ∀ Ln, A = CanonicalAlternative.neck Ln →
      ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, Ln.strong.map y ∈ K)
    (hcap : ∀ Lc deep, A = CanonicalAlternative.cap Lc deep →
      (∀ i, b ≤ t - 2 * (S.scalar t (Lc.chain.centers i))⁻¹) ∧
      (∀ i, ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, (Lc.chain.necks i).map y ∈ K) ∧
      0 < margin ∧ 0 ≤ rho ∧ 3 * rho < R ∧
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x R ⊆ K ∧
      Lc.tube ⊆ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x rho ∧
      ∀ y ∈ Lc.tube,
        10000 / Real.sqrt (S.scalar t x) + margin ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N],
      ∀ {D' : Analysis.TimeInterval.RealTimeInterval} (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N)), IsSolutionOn S' D' →
      Icc a t ⊆ D'.carrier → Ioo a t ⊆ D'.regular →
      ∀ F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞, (V : Set P) ⊆ F.source →
      DifferentialGeometry.Geometry.Neck.MetricComparisonOn S.metric S'.metric F V (Icc b t) ⌈(2 * alpha)⁻¹⌉₊ delta →
      Nonempty (CanonicalAlternative S' D' (2 * alpha) C (F x) t (F '' W)) := by
  rcases hshape with ⟨Ln, rfl⟩ | ⟨Lc, deep, rfl⟩
  · have hmodel : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
      (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith)
    let L₁ := Ln.monoEps heps hmodel
    obtain ⟨delta, hdelta, htr⟩ := L₁.exists_transport_tolerance_of_metricComparisonOn hS ha
      hsmall (hab.trans_le hwindow) hslab hreg V hVcompact hK hKV (hneck Ln rfl)
    refine ⟨delta, hdelta, ?_⟩
    intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF Cmp
    have hlt : t - 2 * (S.scalar t x)⁻¹ < t := by
      have := inv_pos.mpr hQ
      linarith
    have hbt : b < t := hwindow.trans_lt hlt
    have hsub : Icc (t - 2 * (S.scalar t x)⁻¹) t ⊆ Icc b t := Icc_subset_Icc_left hwindow
    obtain ⟨L', _⟩ := htr N S' hS' hslab' hreg' F hF
      (DifferentialGeometry.Geometry.Neck.MetricComparisonOn.restrictTimes Cmp hsub
        (uniqueDiffOn_Icc hlt) fun q s hs y hy v =>
        (Cmp.jet_contDiffOn_of_solutions S hS S' hS' hab hab hbt hslab hreg hslab' hreg' q y
          hy v).differentiableOn (by simp) s (hsub hs))
    exact ⟨CanonicalAlternative.neck L'⟩
  · obtain ⟨hwin, houter, hmargin, hrho, hroom, hball, htube, hdeep⟩ := hcap Lc deep rfl
    obtain ⟨delta, hdelta, htr⟩ := Lc.exists_deep_transport_tolerance_of_metricComparisonOn hS
      ha hsmall heps hab hwin hslab hreg V hVcompact hK hKV hWK houter hQ hmargin hrho hroom
      hball htube hdeep
    refine ⟨delta, hdelta, ?_⟩
    intro N _ _ _ _ _ D' S' hS' hslab' hreg' F hF Cmp
    obtain ⟨L', _, _, _, hdeep'⟩ := htr N S' hS' hslab' hreg' F hF Cmp
    exact ⟨CanonicalAlternative.cap L' hdeep'⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end x_descaf_design_111_25
