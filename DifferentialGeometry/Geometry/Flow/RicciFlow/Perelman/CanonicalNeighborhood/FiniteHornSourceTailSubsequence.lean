module

public import Mathlib.Topology.MetricSpace.Sequences
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicScalarComparison
public import DifferentialGeometry.Geometry.Geodesic.Ray
public import DifferentialGeometry.Topology.Order.IntermediateValue
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IsLUB

public section

public section

open Set

set_option autoImplicit false

private theorem exists_last_eq_of_continuousOn
    {f : ℝ → ℝ} {a b q : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (haq : f a ≤ q) (hqb : q ≤ f b) :
    ∃ c ∈ Icc a b, f c = q ∧ ∀ s ∈ Icc c b, q ≤ f s := by
  rcases lt_or_eq_of_le hqb with hlt | heq
  · obtain ⟨c, hc, hfc, htail⟩ := hcont.exists_eq_and_forall_gt hab haq hlt
    refine ⟨c, Ico_subset_Icc_self hc, hfc, ?_⟩
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hcs
    · rw [hfc]
    · exact (htail s ⟨hcs, hs.2⟩).le
  · refine ⟨b, right_mem_Icc.mpr hab, heq.symm, ?_⟩
    intro s hs
    have hsb : s = b := le_antisymm hs.2 hs.1
    subst s
    exact heq.le

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open _root_.Bundle
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_source_metric_segment
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ)
    (q : (X.term i).M) (hq : (X.term i).basepoint ≠ q) :
    let g := (X.term i).S.metric 0
    let L := DifferentialGeometry.Geometry.Neck.metricDistance g (X.term i).basepoint q
    ∃ gamma : ℝ → (X.term i).M,
      gamma 0 = (X.term i).basepoint ∧ gamma L = q ∧
      ContinuousOn gamma (Icc 0 L) ∧
      ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        DifferentialGeometry.Geometry.Neck.metricDistance g (gamma s) (gamma t) = |s - t| := by
  let g := (X.term i).S.metric 0
  let Y := (X.term i).atTime 0
  let rb : Bundle.RiemannianBundle (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Y.riemBundle
  let rc : IsContinuousRiemannianBundle ThreeSpace (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Y.riemBundle_cont
  let : TopologicalSpace.MetrizableSpace (X.term i).M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term i).M
  let : T3Space (X.term i).M := inferInstance
  let : ConnectedSpace (X.term i).M := X.connected i
  let : RiemannianBundle (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := rb
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := rc
  let : EMetricSpace (X.term i).M := Y.emetricSpace
  let : CompleteSpace (X.term i).M := by
    have htime : (0 : ℝ) ∈ (X.interval i).carrier := by
      rw [X.carrier_eq]
      exact ⟨by linarith [X.depth_pos i], le_rfl⟩
    exact X.complete i 0 htime
  let : MetricSpace (X.term i).M := riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle g
  have hdist (x y : (X.term i).M) : dist x y = DifferentialGeometry.Geometry.Neck.metricDistance g x y := by
    change dist x y = (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y).toReal
    rw [DifferentialGeometry.riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact riemMetric_dist_eq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x y
  have : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term i).M := by
    refine ⟨fun x y => ?_⟩
    rfl
  obtain ⟨gamma, hisom, hzero, hend, _, _⟩ :=
    Geometry.exists_unitSpeed_minimizing_riemannian_geodesic g hEnorm (X.term i).basepoint q hq
  dsimp only
  refine ⟨gamma, hzero, ?_, ?_, ?_⟩
  · simpa only [hdist] using hend
  · have hc := continuousOn_iff_continuous_domRestrict.mpr hisom.continuous
    simpa only [hdist] using hc
  · intro s hs t ht
    have hs' : s ∈ Icc 0 (dist (X.term i).basepoint q) := by simpa only [hdist] using hs
    have ht' : t ∈ Icc 0 (dist (X.term i).basepoint q) := by simpa only [hdist] using ht
    have h := hisom.dist_eq (⟨s, hs'⟩ : Icc 0 (dist (X.term i).basepoint q)) ⟨t, ht'⟩
    simpa only [hdist, Subtype.dist_eq, Real.dist_eq] using h

theorem exists_source_high_scalar_segment
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ)
    (q : (X.term i).M) (hq : 2 < (X.term i).S.scalar 0 q) :
    let g := (X.term i).S.metric 0
    let L := DifferentialGeometry.Geometry.Neck.metricDistance g (X.term i).basepoint q
    ∃ (gamma : ℝ → (X.term i).M) (a : ℝ),
      gamma 0 = (X.term i).basepoint ∧ gamma L = q ∧
      ContinuousOn gamma (Icc 0 L) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        DifferentialGeometry.Geometry.Neck.metricDistance g (gamma s) (gamma t) = |s - t|) ∧
      a ∈ Icc 0 L ∧ (X.term i).S.scalar 0 (gamma a) = 2 ∧
      ∀ s ∈ Icc a L, 2 ≤ (X.term i).S.scalar 0 (gamma s) := by
  have hbase : (X.term i).S.scalar 0 (X.term i).basepoint = 1 := X.base_one i
  have hne : (X.term i).basepoint ≠ q := by
    intro heq
    rw [heq] at hbase
    linarith
  obtain ⟨gamma, hzero, hend, hcont, hdist⟩ := exists_source_metric_segment X i q hne
  let g := (X.term i).S.metric 0
  let L := DifferentialGeometry.Geometry.Neck.metricDistance g (X.term i).basepoint q
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hc : ContinuousOn (fun s => (X.term i).S.scalar 0 (gamma s)) (Icc 0 L) := by
    have hscalar : Continuous (fun x => (X.term i).S.scalar 0 x) := (metricScalar_smooth g).continuous
    exact hscalar.comp_continuousOn hcont
  obtain ⟨a, ha, heq, hhigh⟩ := exists_last_eq_of_continuousOn hL hc
    (show (X.term i).S.scalar 0 (gamma 0) ≤ 2 by rw [hzero, hbase]; norm_num)
    (show 2 ≤ (X.term i).S.scalar 0 (gamma L) by rw [hend]; exact hq.le)
  exact ⟨gamma, a, hzero, hend, hcont, hdist, ha, heq, hhigh⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open _root_.Bundle

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_source_tail_endpoint_distance_lower
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar D : ℝ, 0 < epsStar ∧ 0 < D ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
          ∀ p q : (X.term i).M,
          (X.term i).S.scalar 0 p = 2 →
          2 * D < (X.term i).S.scalar 0 q →
          1 / Real.sqrt 2 < DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) p q := by
  obtain ⟨epsStar, D, hepsStar, hD, hcmp⟩ :=
    exists_scalar_le_mul_scalar_of_modelCurvatureBound hmod
  refine ⟨epsStar, D, hepsStar, hD, ?_⟩
  intro eps heps hsmall sigma hsigma Phi hPhi X i p q hp hq
  let Y := (X.term i).atTime 0
  let rb : Bundle.RiemannianBundle (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Y.riemBundle
  let rc : IsContinuousRiemannianBundle ThreeSpace (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Y.riemBundle_cont
  let : RiemannianBundle (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := rb
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : (X.term i).M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := rc
  have htime : (0 : ℝ) ∈ Set.Icc (-X.depth i) 0 :=
    ⟨neg_nonpos.mpr (X.depth_pos i).le, le_rfl⟩
  let _ : ConnectedSpace (X.term i).M := X.connected i
  by_contra hnot
  have hdist : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) p q ≤
      ENNReal.ofReal (1 / Real.sqrt ((X.term i).S.scalar 0 p)) := by
    apply (ENNReal.le_ofReal_iff_toReal_le
      (riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) p q)
      (by positivity)).mpr
    simpa only [DifferentialGeometry.Geometry.Neck.metricDistance, hp] using le_of_not_gt hnot
  have hp2 : 2 ≤ (X.term i).S.scalar 0 p := by
    rw [hp]
  have hbound := hcmp eps heps hsmall sigma hsigma Phi hPhi X i 0 htime p hp2 q hdist
  rw [hp] at hbound
  linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_eventually_nontrivial_high_scalar_tail
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (heps : 0 < eps) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hX : FiniteControlledRadius X) :
    ∃ epsStar D : ℝ, 0 < epsStar ∧ 0 < D ∧
      (eps ≤ epsStar → ∀ᶠ i in atTop,
      ∃ (gamma : ℝ → (X.term i).M) (L a : ℝ),
        0 ≤ a ∧ a ≤ L ∧ gamma 0 = (X.term i).basepoint ∧ gamma L = hX.points i ∧
        (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
          DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (gamma s) (gamma t) = |s - t|) ∧
        (X.term i).S.scalar 0 (gamma a) = 2 ∧
        (∀ s ∈ Icc a L, 2 ≤ (X.term i).S.scalar 0 (gamma s)) ∧
        1 / Real.sqrt 2 < DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (gamma a) (gamma L)) := by
  obtain ⟨epsStar, D, hepsStar, hD, hcmp⟩ :=
    exists_source_tail_endpoint_distance_lower hmod
  have hcurv : ∀ᶠ i in atTop, max 2 (2 * D) < (X.term i).S.scalar 0 (hX.points i) := by
    exact hX.curvature_limit.eventually_gt_atTop (max 2 (2 * D))
  refine ⟨epsStar, D, hepsStar, hD, ?_⟩
  intro hsmall
  filter_upwards [hcurv] with i hi
  obtain ⟨gamma, a, hzero, hend, hcont, hdist, ha, heq, hhigh⟩ :=
    exists_source_high_scalar_segment X i (hX.points i) (lt_of_le_of_lt (le_max_left _ _) hi)
  have hiD : 2 * D < (X.term i).S.scalar 0 (hX.points i) := lt_of_le_of_lt (le_max_right _ _) hi
  have hsep := hcmp eps heps hsmall sigma hsigma Phi hPhi X i
    (gamma a) (hX.points i) heq hiD
  refine ⟨gamma, DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint (hX.points i),
    a, ha.1, ha.2, hzero, hend, hdist, heq, hhigh, ?_⟩
  simpa only [hend] using hsep

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end
end
end


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_positive_tail_length_subsequence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ hX : FiniteControlledRadius X,
          ∃ (phi : ℕ → ℕ) (ell : ℝ)
            (gamma : ∀ i, ℝ → (X.term (phi i)).M) (a : ℕ → ℝ),
            StrictMono phi ∧ 1 / Real.sqrt 2 ≤ ell ∧ ell ≤ hX.radius ∧ 0 < ell ∧
            let L := fun i => DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (phi i)).S.metric 0)
              (X.term (phi i)).basepoint (hX.points (phi i))
            Tendsto L atTop (𝓝 hX.radius) ∧
            Tendsto (fun i => L i - a i) atTop (𝓝 ell) ∧
            Tendsto (fun i => (X.term (phi i)).S.scalar 0 (gamma i (L i))) atTop atTop ∧
            ∀ i, a i ∈ Icc 0 (L i) ∧
              gamma i 0 = (X.term (phi i)).basepoint ∧ gamma i (L i) = hX.points (phi i) ∧
              ContinuousOn (gamma i) (Icc 0 (L i)) ∧
              (∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i),
                DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (phi i)).S.metric 0) (gamma i s) (gamma i t) =
                  |s - t|) ∧
              (X.term (phi i)).S.scalar 0 (gamma i (a i)) = 2 ∧
              (∀ s ∈ Icc (a i) (L i), 2 ≤ (X.term (phi i)).S.scalar 0 (gamma i s)) ∧
              1 / Real.sqrt 2 < L i - a i := by
  obtain ⟨epsStar, D, hepsStar, hD, hcmp⟩ :=
    exists_source_tail_endpoint_distance_lower hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hsmall sigma hsigma Phi hPhi X hX
  let L : ℕ → ℝ := fun i => DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0)
    (X.term i).basepoint (hX.points i)
  have hcurv := hX.curvature_limit.eventually_gt_atTop (max 2 (2 * D))
  have hupper : ∀ᶠ i in atTop, L i < hX.radius + 1 :=
    hX.distance_limit.eventually (eventually_lt_nhds (lt_add_one hX.radius))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcurv.and hupper)
  have htail : ∀ i : ℕ, ∃ (gamma : ℝ → (X.term (i + N)).M) (a : ℝ),
      a ∈ Icc 0 (L (i + N)) ∧
      gamma 0 = (X.term (i + N)).basepoint ∧ gamma (L (i + N)) = hX.points (i + N) ∧
      ContinuousOn gamma (Icc 0 (L (i + N))) ∧
      (∀ s ∈ Icc 0 (L (i + N)), ∀ t ∈ Icc 0 (L (i + N)),
        DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (i + N)).S.metric 0) (gamma s) (gamma t) = |s - t|) ∧
      (X.term (i + N)).S.scalar 0 (gamma a) = 2 ∧
      (∀ s ∈ Icc a (L (i + N)), 2 ≤ (X.term (i + N)).S.scalar 0 (gamma s)) ∧
      1 / Real.sqrt 2 < L (i + N) - a := by
    intro i
    have hi := hN (i + N) (Nat.le_add_left N i)
    obtain ⟨gamma, a, hzero, hend, hcont, hdist, ha, heq, hhigh⟩ :=
      exists_source_high_scalar_segment X (i + N) (hX.points (i + N))
        (lt_of_le_of_lt (le_max_left _ _) hi.1)
    have hsep := hcmp eps heps hsmall sigma hsigma Phi hPhi X (i + N)
      (gamma a) (hX.points (i + N)) heq (lt_of_le_of_lt (le_max_right _ _) hi.1)
    have hL : 0 ≤ L (i + N) := ha.1.trans ha.2
    have hdist' := hdist a ha (L (i + N)) ⟨hL, le_rfl⟩
    rw [hend, abs_of_nonpos (sub_nonpos.mpr ha.2), neg_sub] at hdist'
    refine ⟨gamma, a, ha, hzero, hend, hcont, hdist, heq, hhigh, ?_⟩
    exact lt_of_lt_of_eq hsep hdist'
  choose gamma a ha hzero hend hcont hdist heq hhigh hsep using htail
  have hmem : ∀ i, L (i + N) - a i ∈ Icc (1 / Real.sqrt 2) (hX.radius + 1) := by
    intro i
    refine ⟨(hsep i).le, ?_⟩
    have hi := (hN (i + N) (Nat.le_add_left N i)).2
    exact (sub_le_self _ (ha i).1).trans hi.le
  obtain ⟨ell, hell, psi, hpsi, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  let phi : ℕ → ℕ := fun i => psi i + N
  have hphi : StrictMono phi := (strictMono_id.add_const N).comp hpsi
  have hLlim : Tendsto (fun i => L (phi i)) atTop (𝓝 hX.radius) :=
    hX.distance_limit.comp hphi.tendsto_atTop
  have htaillim : Tendsto (fun i => L (phi i) - a (psi i)) atTop (𝓝 ell) := hlim
  have hellUpper : ell ≤ hX.radius := by
    exact le_of_tendsto_of_tendsto htaillim hLlim
      (Eventually.of_forall fun i => sub_le_self _ (ha (psi i)).1)
  have hellPos : 0 < ell :=
    lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))) hell.1
  refine ⟨phi, ell, (fun i => gamma (psi i)), (fun i => a (psi i)),
    hphi, hell.1, hellUpper, hellPos, hLlim, htaillim, ?_, ?_⟩
  · have hscalar := hX.curvature_limit.comp hphi.tendsto_atTop
    have hEq : (fun i => (X.term (phi i)).S.scalar 0
        (gamma (psi i) (L (psi i + N)))) =
        (fun i => (X.term (phi i)).S.scalar 0 (hX.points (phi i))) := by
      funext i
      dsimp [phi]
      rw [hend (psi i)]
    rw [hEq]
    simpa only [Function.comp_def] using hscalar
  · intro i
    exact ⟨ha (psi i), hzero (psi i), hend (psi i), hcont (psi i), hdist (psi i),
      heq (psi i), hhigh (psi i), hsep (psi i)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
