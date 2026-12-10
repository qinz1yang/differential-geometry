module

public import DifferentialGeometry.Topology.Compactness.ProductInterval
public import DifferentialGeometry.Analysis.Calculus.Compactness.ExhaustionArzelaAscoli
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologicalSpacePoleEndpointReducedLengthCompactness : TopologicalSpace F.M :=
  F.topology
local instance instChartedSpacePoleEndpointReducedLengthCompactness : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointReducedLengthCompactness : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_subseq_tendstoLocallyUniformly_poleEndpoint_redLength
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ (psi : ℕ → ℕ) (ellC : C(P.M × Ici (1 : ℝ), ℝ)), StrictMono psi ∧
      TendstoLocallyUniformly
        (fun k (z : P.M × Ici (1 : ℝ)) =>
          redLength ((U).term (phi (co.φ (psi k)))).S 0 p
            (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let _ : LocallyCompactSpace (Ici (1 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let K : CompactExhaustion (P.M × Ici (1 : ℝ)) := CompactExhaustion.choice _
  let f : ℕ → P.M × Ici (1 : ℝ) → ℝ := fun k z =>
    redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) z.1) z.2
  have hnonneg (k : ℕ) (z : P.M × Ici (1 : ℝ)) : 0 ≤ f k z := by
    obtain ⟨B, hB⟩ := (hancient (phi (co.φ k))).globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg _ 0 (zero_le_one.trans z.2.property)
    intro s hs w
    simpa only [zero_sub] using (hB (-s) (by
      rw [Neck.ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hs.1) w).1
  have hequi : ∀ n, ∃ N : ℕ,
      Equicontinuous (fun k (z : K n) => f (N + k) z) := by
    intro n
    obtain ⟨J, c, hJ, _, _, embed, hembed, hembed_val⟩ :=
      (K.isCompact n).exists_subset_prod_Icc_of_subset_prod_Ici
    obtain ⟨N, hN⟩ :=
      Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_equicontinuous_poleEndpoint_redLength_tail_on_compact_time_interval (htgt := htgt)
        F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
        (a := 1) (c := c) le_rfl hbase
    refine ⟨N, fun z entourage hEntourage => ?_⟩
    have hpull := hembed.continuousAt.eventually (hN (embed z) entourage hEntourage)
    filter_upwards [hpull] with w hw
    intro k
    simpa only [f, hembed_val] using hw k
  have hbdd : ∀ n, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K n, |f k z| ≤ C := by
    intro n
    obtain ⟨J, c, hJ, _, hcontain, _⟩ :=
      (K.isCompact n).exists_subset_prod_Icc_of_subset_prod_Ici
    obtain ⟨V, _, hcost⟩ :=
      Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
        F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
        (a := 1) (c := c) zero_lt_one hbase
    refine ⟨V, ?_⟩
    filter_upwards [hcost] with k hk
    intro z hz
    rw [abs_of_nonneg (hnonneg k z)]
    exact hk z.1 (hcontain z hz).1 z.2 (hcontain z hz).2
  exact DifferentialGeometry.Analysis.exists_subseq_tendstoLocallyUniformly_of_eventually_equicontinuous
    K f hequi hbdd

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
