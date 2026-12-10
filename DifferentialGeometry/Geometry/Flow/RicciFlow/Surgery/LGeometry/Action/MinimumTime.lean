module

public import Mathlib.Topology.Order.ProjIcc
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Constant
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Minimum.Continuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Density
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPoleAction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_lipschitz_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
    (last : Fin (H.eventCount + 1)) (first : ℝ → Fin (H.eventCount + 1))
    (hle : ∀ b, first b ≤ last)
    (f : ∀ b, (j : H.StageInterval (first b) last) → X → (H.stage j.val).Carrier)
    (hf : ∀ b j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f b j))
    (hinj : ∀ b j, Function.Injective (f b j))
    (hcross : ∀ b (i : Fin H.eventCount) (hi : first b ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f b ⟨i.castSucc,hi,i.castSucc_le_succ.trans hl⟩ z)
        (f b ⟨i.succ,hi.trans i.castSucc_le_succ,hl⟩ z))
    {T b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Icc b₀ b₁, T-b^2 ∈ H.stageDomain (first b))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 b₁, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 b₁, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ b ∈ Icc b₀ b₁, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f b j) (hf b j))
    (hcompare : ∀ t ∈ Ioo 0 b₁, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ*g.inner z w w ≤ (S.metric (T-t^2)).inner z w w)
    (hscalar : ∀ b ∈ Icc b₀ b₁, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (p : (H.stage last).Carrier) (hpoint : ∀ b ∈ Icc b₀ b₁, f b ⟨last,hle b,le_rfl⟩ x = p)
    (hx : x ∈ interior K) (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (γ : ℝ → ℝ → X) (hγ : ∀ b ∈ Icc b₀ b₁, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (γ b))
    (hstart : ∀ b ∈ Icc b₀ b₁, γ b 0 = x)
    (hact : ∀ b ∈ Icc b₀ b₁, lRegularizedAction S T (γ b) 0 b <
      μ*r^2/(2*b)-(2*B/3)*b^3) :
    ∃ m : ℝ → ℝ, (∃ C : ℝ≥0, LipschitzOnWith C m (Icc b₀ b₁)) ∧
      ContinuousOn (fun b => 2*b*m b-6*b^2) (Icc b₀ b₁) ∧
      ∀ b ∈ Icc b₀ b₁, ∃ η : ℝ → X,
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧ MapsTo η (Icc 0 b) K ∧
        m b = lRegularizedAction S T η 0 b ∧
        m b ≤ lRegularizedAction S T (γ b) 0 b ∧
        (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hle b) T B 0 b p
          (f b ⟨first b,le_rfl,hle b⟩ (η b)) ∧
        H.regularizedCost (first b) last (hle b) T B 0 b p
          (f b ⟨first b,le_rfl,hle b⟩ (η b)) = (m b : WithTop ℝ) ∧
        ∀ q : (H.stage (first b)).Carrier,
          (m b : WithTop ℝ) ≤ H.regularizedCost (first b) last (hle b) T B 0 b p q := by
  classical
  have hfamily (b : ℝ) (hb : b ∈ Icc b₀ b₁) :=
    H.exists_regularizedCost_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
      (first b) last (hle b) (f b) (hf b) (hinj b) K hK (hcross b)
      le_rfl (hb₀.trans_le hb.1) (by simpa only [zero_pow two_ne_zero,sub_zero] using hupper)
      (hlower b hb) S hS J hJ (fun t ht => hclock t ⟨ht.1,ht.2.trans hb.2⟩)
      (fun t ht => hreg t ⟨ht.1,ht.2.trans_le hb.2⟩) hsmooth g hμ hr (hmetric b hb)
      (fun t ht => hcompare t ⟨ht.1,ht.2.trans_le hb.2⟩) (hscalar b hb) x hx hfront
      (γ b) (hγ b hb) (hstart b hb) (by simpa only [sub_zero,zero_pow (by norm_num : 3≠0)] using hact b hb)
  choose η hη hη0 hηK hηact hηmem hηcost hηmin using hfamily
  let ηall : ℝ → ℝ → X := fun b => if hb : b ∈ Icc b₀ b₁ then η b hb else fun _ => x
  have heta (b : ℝ) (hb : b ∈ Icc b₀ b₁) : ηall b = η b hb := dite_eq_left hb
  let m := fun b => lRegularizedAction S T (ηall b) 0 b
  have hminall : ∀ b ∈ Icc b₀ b₁, ∀ δ : ℝ → X,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 δ → δ 0 = x →
      lRegularizedAction S T (ηall b) 0 b ≤ lRegularizedAction S T δ 0 b := by
    intro b hb δ hδ hδ0
    have hm := H.action_mem_regularizedC1ActionValues_of_common_curve (first b) last (hle b)
      (f b) (hf b) (hcross b) S hS T le_rfl (hb₀.trans_le hb.1).le
      (by simpa only [zero_pow two_ne_zero,sub_zero] using
        (show T ∈ Icc (H.time last) (H.stageEndTime last) from
          ⟨H.time_le_of_mem_stageDomain hupper,H.le_stageEndTime_of_mem_stageDomain hupper⟩))
      (hlower b hb) (fun t ht => hJ (hclock t ⟨ht.1,ht.2.trans hb.2⟩)) (hmetric b hb) δ hδ
    have hmAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
      (first b) last (hle b) (hscalar b hb) _ _ hm
    have hlecost := H.regularizedCost_le_of_competitor (first b) last (hle b) T B 0 b
      _ _ hmAC
    have hbound := (hηmin b hb (f b ⟨first b,le_rfl,hle b⟩ (δ b))).trans
      (by simpa only [hδ0] using hlecost)
    rw [hηcost b hb] at hbound
    rw [heta b hb]
    exact WithTop.coe_le_coe.mp hbound
  let jlast : H.StageInterval (first b₀) last := ⟨last,hle b₀,le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f b₀ jlast) :=
    .of_continuous_injective_isOpenMap (hf b₀ jlast).contMDiff.continuous (hinj b₀ jlast) (hf b₀ jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  obtain ⟨C,hC⟩ := exists_lipschitzOnWith_action_of_compact_free_endpoint_minimizers S hS T hb₀
    (fun t ht => hJ (hclock t ht)) x ηall K hK
    (fun b hb => by rw [heta b hb]; exact hη b hb)
    (fun b hb => by rw [heta b hb]; exact hη0 b hb)
    (fun b hb => by rw [heta b hb]; exact hηK b hb) hminall
  refine ⟨m,⟨C,hC⟩,?_,?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).mul hC.continuousOn).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  · intro b hb
    refine ⟨η b hb,hη b hb,hη0 b hb,hηK b hb,?_,?_,?_,?_,?_⟩
    · simp only [m,heta b hb]
    · simpa only [m,heta b hb] using hηact b hb
    · simpa only [m,heta b hb,hpoint b hb] using hηmem b hb
    · simpa only [m,heta b hb,hpoint b hb] using hηcost b hb
    · intro q
      have hbound := hηmin b hb q
      rw [hηcost b hb] at hbound
      simpa only [m,heta b hb,hpoint b hb] using hbound

private theorem exists_initial_stages_of_backward_clock
    (H : ObservedHistory.{u}) (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    {T bmax : ℝ} (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀) :
    ∃ first : ℝ → Fin (H.eventCount + 1),
      (∀ b, first₀ ≤ first b) ∧ (∀ b, first b ≤ last) ∧
      ∀ b ∈ Icc 0 bmax, T - b ^ 2 ∈ H.stageDomain (first b) := by
  have hTrange := H.stageDomain_subset last hupper
  have hlrange := H.stageDomain_subset first₀ hlower
  have hclock (b : ℝ) (hb : b ∈ Icc 0 bmax) : T - b ^ 2 ∈ Icc 0 H.horizon := by
    have hsq := pow_le_pow_left₀ hb.1 hb.2 2
    exact ⟨by linarith [hlrange.1],(sub_le_self _ (sq_nonneg b)).trans hTrange.2⟩
  let point := fun b hb => (⟨T - b ^ 2,hclock b hb⟩ : Icc (0 : ℝ) H.horizon)
  let first := fun b => if hb : b ∈ Icc 0 bmax then H.activeStage (point b hb) else last
  refine ⟨first,?_,?_,?_⟩
  · intro b
    dsimp only [first]
    split_ifs with hb
    · exact H.le_activeStage (point b hb) first₀
        ((H.time_le_of_mem_stageDomain hlower).trans (sub_le_sub_left
          (pow_le_pow_left₀ hb.1 hb.2 2) T))
    · exact hle
  · intro b
    dsimp only [first]
    split_ifs with hb
    · have hpoint : point b hb ≤ (⟨T,hTrange⟩ : Icc (0 : ℝ) H.horizon) :=
        sub_le_self _ (sq_nonneg b)
      have hh := H.activeStage_mono hpoint
      rwa [(H.mem_stageDomain_iff ⟨T,hTrange⟩ last).mp hupper] at hh
    · exact le_rfl
  · intro b hb
    change T - b ^ 2 ∈ H.stageDomain (if h : b ∈ Icc 0 bmax then H.activeStage (point b h) else last)
    rw [dite_eq_left hb]
    exact H.activeStage_mem (point b hb)

theorem exists_short_negative_continuous_spatial_minimum_of_joint_history_metric
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc,hi,i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ,hi.trans i.castSucc_le_succ,hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ δ →
      ∃ (first : ℝ → Fin (H.eventCount+1)) (hfirst : ∀ b, first₀ ≤ first b) (hlast : ∀ b, first b ≤ last)
        (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        (∃ C : ℝ≥0, LipschitzOnWith C m (Icc b₀ δ)) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Icc b₀ δ) ∧
        ∀ b ∈ Icc b₀ δ, 2*b*m b-6*b^2 < 0 ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ,ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last,hle,le_rfl⟩ x)
              (f ⟨first b,hfirst b,hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last,hle,le_rfl⟩ x)
              (f ⟨first b,hfirst b,hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last,hle,le_rfl⟩ x) q := by
  obtain ⟨μ,r,δ,hμ,hr,hδ,hδmax,hcompare,hfront,hseed⟩ :=
    exists_lRegularizedAction_const_lt_compact_barrier S hS T B hbmax
      (fun t ht => hJ (hclock t ht)) x K hK hx
  refine ⟨δ,hδ,hδmax,?_⟩
  intro b₀ hb₀ hb₀δ
  obtain ⟨first,hfirst,hlast,hfirstclock⟩ := exists_initial_stages_of_backward_clock H first₀ last hle hupper hlower
  let fb := fun b (j : H.StageInterval (first b) last) =>
    f ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩
  let hfb := fun b (j : H.StageInterval (first b) last) =>
    hf ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩
  have hend (b : ℝ) (hb : b ∈ Icc b₀ δ) (j : Fin (H.eventCount+1)) :
      H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T bmax j := by
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (max_le_max_right (H.time j)
      (sub_le_sub_left (pow_le_pow_left₀ (hb₀.trans_le hb.1).le (hb.2.trans hδmax) 2) T)) T
  have hmet : ∀ b ∈ Icc b₀ δ, ∀ j : H.StageInterval (first b) last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (fb b j) (hfb b j) := by
    intro b hb j t ht
    exact hmetric ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩ t
      ⟨ht.1,ht.2.trans_le (hend b hb j.val)⟩
  obtain ⟨m,hLip,hCont,hm⟩ := H.exists_lipschitz_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
    last first hlast fb hfb (fun b j => hinj _)
    (fun b i hi hl z => hcross i ((hfirst b).trans hi) hl z) hb₀ hupper
    (fun b hb => hfirstclock b ⟨(hb₀.trans_le hb.1).le,hb.2.trans hδmax⟩)
    S hS J hJ (fun t ht => hclock t ⟨ht.1,ht.2.trans hδmax⟩)
    (fun t ht => hreg t ⟨ht.1,ht.2.trans_le hδmax⟩) hsmooth K hK (S.metric T) hμ.le hr hmet
    (fun t ht => hcompare t ⟨ht.1.le,ht.2.le.trans hδmax⟩)
    (fun b hb j t ht => hscalar ⟨j.val,(hfirst b).trans j.property.1,j.property.2⟩ t
      ⟨ht.1,ht.2.trans_le (hend b hb j.val)⟩)
    x (f ⟨last,hle,le_rfl⟩ x) (fun _ _ => rfl) hx hfront
    (fun _ _ => x) (fun _ _ => contMDiff_const) (fun _ _ => rfl)
    (fun b hb => (hseed b ⟨hb₀.trans_le hb.1,hb.2⟩).1)
  refine ⟨first,hfirst,hlast,m,hfirstclock,hLip,hCont,?_⟩
  intro b hb
  obtain ⟨η,hη,hη0,hηK,hval,hseedle,hmem,hcost,hmin⟩ := hm b hb
  refine ⟨?_,η,hη,hη0,hηK,hval,hmem,hcost,hmin⟩
  have hbp : 0 < b := hb₀.trans_le hb.1
  have hh := mul_le_mul_of_nonneg_left hseedle (by positivity : 0 ≤ 2*b)
  have hn := (hseed b ⟨hb₀.trans_le hb.1,hb.2⟩).2
  linarith

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
private theorem spatial_cost_minimum_value_eq
    (H : ObservedHistory.{u}) {j k last : Fin (H.eventCount + 1)}
    (heq : j = k) (hj : j ≤ last) (hk : k ≤ last) (T B v : ℝ) (p : (H.stage last).Carrier)
    {A C : ℝ}
    (hA : ∃ q : (H.stage j).Carrier, H.regularizedCost j last hj T B 0 v p q = (A : WithTop ℝ))
    (hAmin : ∀ q : (H.stage j).Carrier, (A : WithTop ℝ) ≤ H.regularizedCost j last hj T B 0 v p q)
    (hC : ∃ q : (H.stage k).Carrier, H.regularizedCost k last hk T B 0 v p q = (C : WithTop ℝ))
    (hCmin : ∀ q : (H.stage k).Carrier, (C : WithTop ℝ) ≤ H.regularizedCost k last hk T B 0 v p q) : A = C := by
  subst k
  obtain ⟨q, hq⟩ := hA
  obtain ⟨z, hz⟩ := hC
  have hac := hAmin z
  have hca := hCmin q
  rw [hz] at hac
  rw [hq] at hca
  exact le_antisymm (WithTop.coe_le_coe.mp hac) (WithTop.coe_le_coe.mp hca)

private theorem spatial_cost_infimum_eq
    (H : ObservedHistory.{u}) {j last : Fin (H.eventCount + 1)}
    (hj : j ≤ last) (T B v : ℝ) (p : (H.stage last).Carrier) {A : ℝ}
    (hA : ∃ q : (H.stage j).Carrier, H.regularizedCost j last hj T B 0 v p q = (A : WithTop ℝ))
    (hAmin : ∀ q : (H.stage j).Carrier, (A : WithTop ℝ) ≤ H.regularizedCost j last hj T B 0 v p q) :
    sInf (Set.range (H.regularizedCost j last hj T B 0 v p)) = (A : WithTop ℝ) := by
  obtain ⟨q, hq⟩ := hA
  have hmem : (A : WithTop ℝ) ∈ Set.range (H.regularizedCost j last hj T B 0 v p) := ⟨q, hq⟩
  have hbdd : BddBelow (Set.range (H.regularizedCost j last hj T B 0 v p)) := by
    refine ⟨(A : WithTop ℝ), ?_⟩
    rintro c ⟨z, rfl⟩
    exact hAmin z
  apply le_antisymm (csInf_le hbdd hmem)
  exact le_csInf ⟨A, hmem⟩ (by rintro c ⟨z, rfl⟩; exact hAmin z)

private theorem spatial_minimum_endpoint_transfer
    (H : ObservedHistory.{u}) {X : Type u} {first₀ last j k : Fin (H.eventCount + 1)}
    (hle : first₀ ≤ last) (heq : j = k) (hj₀ : first₀ ≤ j) (hjl : j ≤ last)
    (hk₀ : first₀ ≤ k) (hkl : k ≤ last)
    (f : (i : H.StageInterval first₀ last) → X → (H.stage i.val).Carrier)
    (T B b c : ℝ) (x y : X)
    (hmem : (c : WithTop ℝ) ∈ H.regularizedActionValues j last hjl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨j, hj₀, hjl⟩ y))
    (hcost : H.regularizedCost j last hjl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨j, hj₀, hjl⟩ y) = (c : WithTop ℝ))
    (hmin : ∀ q : (H.stage j).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost j last hjl T B 0 b (f ⟨last, hle, le_rfl⟩ x) q) :
    (c : WithTop ℝ) ∈ H.regularizedActionValues k last hkl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨k, hk₀, hkl⟩ y) ∧
    H.regularizedCost k last hkl T B 0 b
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨k, hk₀, hkl⟩ y) = (c : WithTop ℝ) ∧
    ∀ q : (H.stage k).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost k last hkl T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  subst k
  exact ⟨hmem, hcost, hmin⟩

variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
theorem exists_continuous_spatial_cost_minimum_near_pole
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧
      ∃ (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
        (hlast : ∀ b, first b ≤ last) (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        ContinuousOn m (Ioc 0 δ) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        ∀ b ∈ Ioc 0 δ,
          2*b*m b-6*b^2 < 0 ∧
          sInf (Set.range (H.regularizedCost (first b) last (hlast b) T B 0 b
            (f ⟨last, hle, le_rfl⟩ x))) = (m b : WithTop ℝ) ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last, hle, le_rfl⟩ x) (f ⟨first b, hfirst b, hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x)
              (f ⟨first b, hfirst b, hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  classical
  obtain ⟨δ, hδ, hδmax, hrows⟩ := H.exists_short_negative_continuous_spatial_minimum_of_joint_history_metric
    first₀ last hle f hf hinj hcross hbmax hupper hlower S hS J hJ hclock hreg hsmooth
      K hK B hmetric hscalar x hx
  choose firstRow hfirstRow hlastRow value hclockRow hLipRow hContRow hdata using hrows
  let a₀ := δ/2
  have ha₀ : 0 < a₀ := half_pos hδ
  have ha₀δ : a₀ ≤ δ := by dsimp [a₀]; linarith
  let first := firstRow a₀ ha₀ ha₀δ
  let hfirst := hfirstRow a₀ ha₀ ha₀δ
  let hlast := hlastRow a₀ ha₀ ha₀δ
  have hfirstclock : ∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b) :=
    hclockRow a₀ ha₀ ha₀δ
  let m := fun b => if hb : b ∈ Ioc 0 δ then value (b/2) (half_pos hb.1) (by linarith [hb.2]) b else 0
  have hroweq (a b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hb : b ∈ Icc a δ) :
      firstRow a ha haδ b = first b := by
    have hleft := hclockRow a ha haδ b ⟨ha.le.trans hb.1, hb.2.trans hδmax⟩
    have hright := hfirstclock b ⟨ha.le.trans hb.1, hb.2.trans hδmax⟩
    exact H.pairwise_disjoint_stageDomain.eq (Set.not_disjoint_iff.mpr ⟨T-b^2, hleft, hright⟩)
  have hvaluesEq (a c b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hc : 0 < c) (hcδ : c ≤ δ)
      (hbA : b ∈ Icc a δ) (hbC : b ∈ Icc c δ) : value a ha haδ b = value c hc hcδ b := by
    obtain ⟨_, ηA, _, _, _, _, _, hcostA, hminA⟩ := hdata a ha haδ b hbA
    obtain ⟨_, ηC, _, _, _, _, _, hcostC, hminC⟩ := hdata c hc hcδ b hbC
    exact spatial_cost_minimum_value_eq H ((hroweq a b ha haδ hbA).trans (hroweq c b hc hcδ hbC).symm)
      _ _ T B b (f ⟨last, hle, le_rfl⟩ x) ⟨_, hcostA⟩ hminA ⟨_, hcostC⟩ hminC
  have hmrow (a b : ℝ) (ha : 0 < a) (haδ : a ≤ δ) (hb : b ∈ Icc a δ) :
      m b = value a ha haδ b := by
    have hb0 : 0 < b := ha.trans_le hb.1
    dsimp only [m]
    rw [dite_eq_left ⟨hb0, hb.2⟩]
    exact hvaluesEq (b/2) a b (half_pos hb0) (by linarith [hb.2]) ha haδ
      ⟨by linarith, hb.2⟩ hb
  have hmcont : ContinuousOn m (Ioc 0 δ) := by
    intro b hb
    let a := b/2
    have ha : 0 < a := half_pos hb.1
    have haδ : a ≤ δ := by dsimp [a]; linarith [hb.2]
    obtain ⟨C, hC⟩ := hLipRow a ha haδ
    have hbA : b ∈ Icc a δ := ⟨by dsimp [a]; linarith [hb.1], hb.2⟩
    have hnb : Icc a δ ∈ 𝓝[Ioc 0 δ] b := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show a < b by dsimp [a]; linarith [hb.1]))] with c hc hca
      exact ⟨hca.le, hc.2⟩
    apply ((hC.continuousOn b hbA).mono_of_mem_nhdsWithin hnb).congr_of_eventuallyEq ?_
      (hmrow a b ha haδ hbA)
    filter_upwards [hnb] with c hc
    exact hmrow a c ha haδ hc
  refine ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, ?_, ?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).mul hmcont).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  · intro b hb
    let a := b/2
    have ha : 0 < a := half_pos hb.1
    have haδ : a ≤ δ := by dsimp [a]; linarith [hb.2]
    have hbA : b ∈ Icc a δ := ⟨by dsimp [a]; linarith [hb.1], hb.2⟩
    have heq := hroweq a b ha haδ hbA
    obtain ⟨hneg, η, hη, hη0, hηK, hval, hmem, hcost, hmin⟩ := hdata a ha haδ b hbA
    have hmval := hmrow a b ha haδ hbA
    obtain ⟨hmem', hcost', hmin'⟩ := spatial_minimum_endpoint_transfer H hle heq
      (hfirstRow a ha haδ b) (hlastRow a ha haδ b) (hfirst b) (hlast b)
      f T B b (value a ha haδ b) x (η b) hmem hcost hmin
    rw [← hmval] at hmem' hcost' hmin'
    have hval' : m b = lRegularizedAction S T η 0 b := hmval.trans hval
    exact ⟨by simpa only [hmval] using hneg,
      spatial_cost_infimum_eq H (hlast b) T B b _ ⟨_, hcost'⟩ hmin',
      η, hη, hη0, hηK, hval', hmem', hcost', hmin'⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

private theorem action_le_of_spatial_cost_lower_bound
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    {T B b c : ℝ} (hb : 0 ≤ b)
    (hupper : T ∈ H.stageDomain last) (hlower : T-b^2 ∈ H.stageDomain first)
    (hclock : ∀ t ∈ Icc 0 b, T-t^2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X)
    (hmin : ∀ q : (H.stage first).Carrier, (c : WithTop ℝ) ≤
      H.regularizedCost first last hle T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ) (hγ0 : γ 0 = x) :
    c ≤ lRegularizedAction S T γ 0 b := by
  have hm := H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross
    S hS T le_rfl hb (by simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩))
    hlower hclock hmetric γ hγ
  have hmAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    first last hle hscalar _ _ hm
  have hlecost := H.regularizedCost_le_of_competitor first last hle T B 0 b _ _ hmAC
  have hbound := (hmin (f ⟨first, le_rfl, hle⟩ (γ b))).trans
    (by simpa only [hγ0] using hlecost)
  exact WithTop.coe_le_coe.mp hbound

private theorem exists_free_endpoint_minimizers_of_spatial_cost_minima
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (hclock : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q) :
    ∃ η : ℝ → ℝ → X,
      (∀ b ∈ Ioc 0 δ, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (η b)) ∧
      (∀ b ∈ Ioc 0 δ, η b 0 = x) ∧
      (∀ b ∈ Ioc 0 δ, m b = lRegularizedAction S T (η b) 0 b) ∧
      ∀ b ∈ Ioc 0 δ, ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ → γ 0 = x →
        lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T γ 0 b := by
  classical
  choose η hη hη0 hηact hηmin using hm
  let allη := fun b => if hb : b ∈ Ioc 0 δ then η b hb else fun _ => x
  have hall (b : ℝ) (hb : b ∈ Ioc 0 δ) : allη b = η b hb := dite_eq_left hb
  refine ⟨allη, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hall b hb]
    exact hη b hb
  · intro b hb
    rw [hall b hb]
    exact hη0 b hb
  · intro b hb
    rw [hall b hb]
    exact hηact b hb
  · intro b hb γ hγ hγ0
    rw [hall b hb, ← hηact b hb]
    let fb := fun (j : H.StageInterval (first b) last) =>
      f ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩
    let hfb := fun (j : H.StageInterval (first b) last) =>
      hf ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩
    have hend (j : Fin (H.eventCount + 1)) :
        H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T δ j :=
      H.regularizedStageEnd_monotoneOn T j hb.1.le (hb.1.le.trans hb.2) hb.2
    exact action_le_of_spatial_cost_lower_bound H (first b) last (hlast b) fb hfb
      (fun i hi hl z => hcross i ((hfirst b).trans hi) hl z) S hS hb.1.le hupper
      (hlower b hb) (fun t ht => hclock t ⟨ht.1, ht.2.trans hb.2⟩)
      (fun j t ht => hmetric ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
      (fun j t ht => hscalar ⟨j.val, (hfirst b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
      x (hηmin b hb) γ hγ hγ0

theorem exists_time_upper_support_of_spatial_cost_minima
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : Function.Injective (f ⟨last, hle, le_rfl⟩))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hδ : 0 < δ) (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (hreg : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.regular)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    {tau eps : ℝ} (htau : tau ∈ Ioo 0 (δ^2)) (heps : 0 < eps) :
    ∃ (phi : ℝ → ℝ) (d : ℝ),
      (∀ᶠ rho in 𝓝 tau, 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho ≤ phi rho) ∧
      phi tau = 2 * Real.sqrt tau * m (Real.sqrt tau) - 6*tau ∧
      HasDerivAt phi d tau ∧ d ≤ eps := by
  obtain ⟨η, hη, hη0, hηact, hηmin⟩ := exists_free_endpoint_minimizers_of_spatial_cost_minima
    H first₀ last hle f hf hcross first hfirst hlast hupper hlower S hS
    (fun t ht => D.regular_subset (hreg t ht)) hmetric hscalar x m hm
  let jlast : H.StageInterval first₀ last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous hinj (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  let : PseudoMetricSpace X := _root_.TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hsqrt (rho : ℝ) (hrho : rho ∈ Ioo 0 (δ^2)) : Real.sqrt rho ∈ Ioc 0 δ := by
    exact ⟨Real.sqrt_pos.mpr hrho.1, ((Real.sqrt_lt hrho.1.le hδ.le).mpr hrho.2).le⟩
  have hslab : Icc (T - δ^2) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T-t := sub_nonneg.mpr ht.2
    have hs : Real.sqrt (T-t) ∈ Icc 0 δ :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left hδ.le).mpr (by linarith [ht.1])⟩
    have hh := hreg (Real.sqrt (T-t)) hs
    simpa only [Real.sq_sqrt hnonneg, sub_sub_cancel] using hh
  obtain ⟨phi, d, hbound, hcontact, hd, hde⟩ :=
    exists_time_upper_support_of_free_endpoint_minimizers S hS T (δ^2) tau htau.1 htau.2 hslab x
      (fun rho => η (Real.sqrt rho))
      (fun rho hrho => hη _ (hsqrt rho hrho))
      (fun rho hrho => hη0 _ (hsqrt rho hrho))
      (fun rho hrho => hηmin _ (hsqrt rho hrho)) eps heps
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  refine ⟨phi, d, ?_, ?_, hd, hde⟩
  · filter_upwards [hbound, isOpen_Ioo.mem_nhds htau] with rho hrho hrt
    simpa only [← hηact _ (hsqrt rho hrt), hdim, show (2:ℝ)*3=6 by norm_num] using hrho
  · simpa only [← hηact _ (hsqrt tau htau), hdim, show (2:ℝ)*3=6 by norm_num] using hcontact

theorem antitoneOn_scaled_spatial_cost_minimum
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : Function.Injective (f ⟨last, hle, le_rfl⟩))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
    (hlast : ∀ b, first b ≤ last)
    {T B δ : ℝ} (hδ : 0 < δ) (hupper : T ∈ H.stageDomain last)
    (hlower : ∀ b ∈ Ioc 0 δ, T-b^2 ∈ H.stageDomain (first b))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (hreg : ∀ t ∈ Icc 0 δ, T-t^2 ∈ D.regular)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T δ j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (m : ℝ → ℝ)
    (hm : ∀ b ∈ Ioc 0 δ, ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      m b = lRegularizedAction S T η 0 b ∧
      ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
        H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q)
    (hcont : ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ)) :
    AntitoneOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) := by
  have hsqrt (rho : ℝ) (hrho : rho ∈ Ioc 0 (δ^2)) : Real.sqrt rho ∈ Ioc 0 δ :=
    ⟨Real.sqrt_pos.mpr hrho.1, (Real.sqrt_le_left hδ.le).mpr hrho.2⟩
  have hc : ContinuousOn (fun rho => 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho)
      (Ioc 0 (δ^2)) := by
    have hh := hcont.comp Real.continuous_sqrt.continuousOn hsqrt
    apply hh.congr
    intro rho hrho
    dsimp only [Function.comp_def]
    rw [Real.sq_sqrt hrho.1.le]
  have ha : AntitoneOn (fun rho => 2 * Real.sqrt rho * m (Real.sqrt rho) - 6*rho)
      (Ioc 0 (δ^2)) := by
    apply DifferentialGeometry.antitoneOn_Ioc_of_deriv_upper_support_le_pos hc
    intro tau htau eps heps
    obtain ⟨phi, d, hbound, hcontact, hd, hde⟩ :=
      H.exists_time_upper_support_of_spatial_cost_minima first₀ last hle f hf hinj hcross
        first hfirst hlast hδ hupper hlower S hS hreg hmetric hscalar x m hm htau heps
    exact ⟨phi, d, hcontact, hbound.filter_mono nhdsWithin_le_nhds, hd.hasDerivWithinAt, hde⟩
  intro a ha₀ b hb hab
  have hasq : a^2 ∈ Ioc 0 (δ^2) := ⟨sq_pos_of_pos ha₀.1, pow_le_pow_left₀ ha₀.1.le ha₀.2 2⟩
  have hbsq : b^2 ∈ Ioc 0 (δ^2) := ⟨sq_pos_of_pos hb.1, pow_le_pow_left₀ hb.1.le hb.2 2⟩
  simpa only [Real.sqrt_sq ha₀.1.le, Real.sqrt_sq hb.1.le] using
    ha hasq hbsq (pow_le_pow_left₀ ha₀.1.le hab 2)

theorem exists_antitone_spatial_cost_minimum_near_pole
    (first₀ last : Fin (H.eventCount + 1)) (hle : first₀ ≤ last)
    (f : (j : H.StageInterval first₀ last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first₀ ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T bmax : ℝ} (hbmax : 0 < bmax)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - bmax ^ 2 ∈ H.stageDomain first₀)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ J)
    (hreg : ∀ t ∈ Icc 0 bmax, T-t^2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (K : Set X) (hK : IsCompact K) (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      S.metric (T-t^2) = localPullMetric (H.stageMetric j.val (T-t^2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first₀ last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T bmax j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T-t^2)) z)
    (x : X) (hx : x ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ bmax ∧
      ∃ (first : ℝ → Fin (H.eventCount + 1)) (hfirst : ∀ b, first₀ ≤ first b)
        (hlast : ∀ b, first b ≤ last) (m : ℝ → ℝ),
        (∀ b ∈ Icc 0 bmax, T-b^2 ∈ H.stageDomain (first b)) ∧
        ContinuousOn m (Ioc 0 δ) ∧
        ContinuousOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        AntitoneOn (fun b => 2*b*m b-6*b^2) (Ioc 0 δ) ∧
        ∀ b ∈ Ioc 0 δ,
          2*b*m b-6*b^2 < 0 ∧
          sInf (Set.range (H.regularizedCost (first b) last (hlast b) T B 0 b
            (f ⟨last, hle, le_rfl⟩ x))) = (m b : WithTop ℝ) ∧
          ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0=x ∧ MapsTo η (Icc 0 b) K ∧
            m b = lRegularizedAction S T η 0 b ∧
            (m b : WithTop ℝ) ∈ H.regularizedActionValues (first b) last (hlast b) T B 0 b
              (f ⟨last, hle, le_rfl⟩ x) (f ⟨first b, hfirst b, hlast b⟩ (η b)) ∧
            H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x)
              (f ⟨first b, hfirst b, hlast b⟩ (η b)) = (m b : WithTop ℝ) ∧
            ∀ q : (H.stage (first b)).Carrier, (m b : WithTop ℝ) ≤
              H.regularizedCost (first b) last (hlast b) T B 0 b (f ⟨last, hle, le_rfl⟩ x) q := by
  obtain ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, hcont, hm⟩ :=
    H.exists_continuous_spatial_cost_minimum_near_pole first₀ last hle f hf hinj hcross
      hbmax hupper hlower S hS J hJ hclock (fun t ht => hreg t ⟨ht.1.le, ht.2.le⟩)
      hsmooth K hK B hmetric hscalar x hx
  refine ⟨δ, hδ, hδmax, first, hfirst, hlast, m, hfirstclock, hmcont, hcont, ?_, hm⟩
  apply H.antitoneOn_scaled_spatial_cost_minimum first₀ last hle f hf
    (hinj ⟨last, hle, le_rfl⟩) hcross first hfirst hlast hδ hupper
    (fun b hb => hfirstclock b ⟨hb.1.le, hb.2.trans hδmax⟩) S hS
    (fun t ht => hreg t ⟨ht.1, ht.2.trans hδmax⟩)
    (fun j t ht => hmetric j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val hδ.le hbmax.le hδmax)⟩)
    (fun j t ht => hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val hδ.le hbmax.le hδmax)⟩) x m ?_ hcont
  intro b hb
  obtain ⟨_, _, η, hη, hη0, _, hval, _, _, hmin⟩ := hm b hb
  exact ⟨η, hη, hη0, hval, hmin⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_regularizedCost_spatial_minimum_of_tendsto_time_of_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ioo 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo 0 v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (time : ℕ → ℝ) (htime : ∀ n, time n ∈ Icc 0 v) (hlim : Tendsto time atTop (𝓝 v))
    (α : ℕ → ℝ → X) (hα : ∀ n, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (α n))
    (hstart : ∀ n, α n 0 = x) (hend : ∀ n, α n (time n) ∈ K)
    {A L : ℝ} (hAL : A < L) (hact : ∀ n, lRegularizedAction S T (α n) 0 (time n) ≤ A)
    (hbarrier : L ≤ μ * r ^ 2 / (2 * v) - (2 * B / 3) * v ^ 3) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < L ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  let : PseudoMetricSpace X := _root_.TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨_, γ, hγ, hγ0, _, hγact⟩ := exists_lRegularizedAction_lt_of_tendsto_time S
    hS.smoothMetric ⟨hS.scalarCont⟩ T v K hK (fun t ht => hJ (hclock t ht))
    time htime hlim α hα x hstart hend hAL hact
  obtain ⟨η, hη, hη0, hηK, hηact, hmem, hcost, hmin⟩ :=
    H.exists_regularizedCost_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
      first last hle f hf hinj K hK hcross le_rfl hv
      (by simpa only [zero_pow two_ne_zero, sub_zero] using hupper) hlower S hS
      J hJ hclock hreg hsmooth g hμ hr hmetric hcompare hscalar x hx hfront γ hγ hγ0
      (by simpa only [sub_zero, zero_pow (by norm_num : 3 ≠ 0)] using hγact.trans_le hbarrier)
  exact ⟨η, hη, hη0, hηK, hηact.trans_lt hγact, hmem, hcost, hmin⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal NNReal Topology BigOperators
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
private theorem linear_le_inverse_cubic_barrier {c B C v b : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hb : 0 < b) (hbv : b ≤ v)
    (hguard : 2 * c * v ^ 2 + (4 * B / 3) * v ^ 4 ≤ C) :
    c * b ≤ C / (2 * b) - (2 * B / 3) * b ^ 3 := by
  have h2 := pow_le_pow_left₀ hb.le hbv 2
  have h4 := pow_le_pow_left₀ hb.le hbv 4
  have hpoly : 2 * c * b ^ 2 + (4 * B / 3) * b ^ 4 ≤ C := by
    have hh2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * c)
    have hh4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * B / 3)
    linarith only [hguard, hh2, hh4]
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (by positivity : 0 < 2 * b)).mpr
  have hmain : (c * b + (2 * B / 3) * b ^ 3) * (2 * b) =
      2 * c * b ^ 2 + (4 * B / 3) * b ^ 4 := by ring
  calc
    (c * b + (2 * B / 3) * b ^ 3) * (2 * b)
        = 2 * c * b ^ 2 + (4 * B / 3) * b ^ 4 := hmain
    _ ≤ C := hpoly

variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

private theorem mapsTo_of_common_curve_stage_action_sublevels
    (H : ObservedHistory.{u})
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T b L : ℝ} (hb : 0 ≤ b)
    (hupper : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - b ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (htime : ∀ t ∈ Icc 0 b, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (x : X)
    (hconf : ∀ α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) →
      α ⟨last, hle, le_rfl⟩ 0 = f ⟨last, hle, le_rfl⟩ x →
      (∀ (k : Fin H.eventCount) (hk : first ≤ k.castSucc) (hl : k.succ ≤ last),
        ∃ z : (H.event k).old,
          z.val.val = α ⟨k.castSucc, hk, k.castSucc_le_succ.trans hl⟩
            (Real.sqrt (T - H.time k.succ)) ∧
          (H.event k).oldOutput z = α ⟨k.succ, hk.trans k.castSucc_le_succ, hl⟩
            (Real.sqrt (T - H.time k.succ))) →
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) < L →
      ∀ j : H.StageInterval first last, MapsTo (α j)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) (f j '' K))
    (α : ℝ → X) (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hα0 : α 0 = x) (hαact : lRegularizedAction S T α 0 b < L) :
    MapsTo α (Icc 0 b) K := by
  obtain ⟨hint, hsum⟩ := H.intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve
    first last hle f hf S hS T le_rfl hb hupper hlower htime hmetric α hα
  have hstay : ∀ j : H.StageInterval first last, MapsTo (f j ∘ α)
      (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) (f j '' K) :=
    hconf (fun j => f j ∘ α) (fun j => ((hf j).contMDiff.of_le (by norm_num)).comp hα) hint
      (by change f ⟨last, hle, le_rfl⟩ (α 0) = _; rw [hα0])
      (fun k hk hl => by
        obtain ⟨z, _, hz, hzg⟩ := hcross k hk hl (α (Real.sqrt (T - H.time k.succ)))
        exact ⟨z, hz, hzg⟩)
      (hsum.trans_lt hαact)
  exact H.mapsTo_of_stage_projections_mem first last hle f hinj K le_rfl
    (H.time_le_of_mem_stageDomain hlower) hupper.2 α hstay

theorem exists_regularizedCost_spatial_minimum_of_compact_history_action_sublevels
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ico 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (B : ℝ)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X)
    (hconf : ∀ (i : Fin (H.eventCount + 1)) (hfi : first ≤ i) (hil : i ≤ last),
      ∀ b ∈ Ioc 0 v, T - b ^ 2 ∈ H.stageDomain i →
      ∀ α : (j : H.StageInterval i last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) →
      α ⟨last, hil, le_rfl⟩ 0 = f ⟨last, hle, le_rfl⟩ x →
      (∀ (k : Fin H.eventCount) (hki : i ≤ k.castSucc) (hkl : k.succ ≤ last),
        ∃ z : (H.event k).old,
          z.val.val = α ⟨k.castSucc, hki, k.castSucc_le_succ.trans hkl⟩
            (Real.sqrt (T - H.time k.succ)) ∧
          (H.event k).oldOutput z = α ⟨k.succ, hki.trans k.castSucc_le_succ, hkl⟩
            (Real.sqrt (T - H.time k.succ))) →
      (∑ j : H.StageInterval i last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val)) < 3 * b →
      ∀ j : H.StageInterval i last, MapsTo (α j)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val))
        (f ⟨j.val, hfi.trans j.property.1, j.property.2⟩ '' K)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < 3 * v ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  classical
  obtain ⟨δ, hδ, hδv, hseed⟩ := exists_pos_lRegularizedAction_const_lt_linear S hS T hv
    (fun t ht => hJ (hclock t ht)) x (by norm_num : (0 : ℝ) < 3)
  let b₀ := δ / 2
  have hb₀ : 0 < b₀ := half_pos hδ
  have hb₀δ : b₀ ≤ δ := by dsimp only [b₀]; linarith only [hδ]
  have hb₀v : b₀ < v := by dsimp only [b₀]; linarith only [hδ, hδv]
  have hseed₀ := hseed b₀ ⟨hb₀, hb₀δ⟩
  obtain ⟨firstTime, hfirstTime, hlastTime, hfirstClock⟩ :=
    exists_initial_stages_of_backward_clock H first last hle hupper hlower
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  have hupperIcc : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩)
  have hcompact : ∀ b ∈ Ico b₀ v, ∀ α : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α →
      α 0 = x → lRegularizedAction S T α 0 b < 3 * b → MapsTo α (Icc 0 b) K := by
    intro b hb α hα hα0 hαact
    have hb0 : 0 < b := hb₀.trans_le hb.1
    let fb : (j : H.StageInterval (firstTime b) last) → X → (H.stage j.val).Carrier :=
      fun j => f ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩
    let hfb : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fb j) :=
      fun j => hf ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩
    have htimeb := hfirstClock b ⟨hb0.le, hb.2.le⟩
    have hend (j : Fin (H.eventCount + 1)) :
        H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T v j :=
      H.regularizedStageEnd_monotoneOn T j hb0.le hv.le hb.2.le
    exact mapsTo_of_common_curve_stage_action_sublevels H (firstTime b) last (hlastTime b)
      fb hfb (fun j => hinj _) K
      (fun k hki hkl z => hcross k ((hfirstTime b).trans hki) hkl z)
      hb0.le hupperIcc htimeb S hS
      (fun t ht => hJ (hclock t ⟨ht.1, ht.2.trans hb.2.le⟩))
      (fun j t ht => hmetric ⟨j.val, (hfirstTime b).trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (hend j.val)⟩) x
      (hconf (firstTime b) (hfirstTime b) (hlastTime b) b ⟨hb0, hb.2.le⟩ htimeb)
      α hα hα0 hαact
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  obtain ⟨_, _, _, _, _, _, _, _, γ, hγ, hγ0, _, hγact⟩ :=
    exists_lRegularizedAction_lt_linear_at_carrier_endpoint_of_compact_action_sublevels
      S hS T hb₀ hb₀v (fun t ht => hJ (hclock t ht)) hreg x K hK (fun _ => x)
      contMDiff_const rfl (by simpa only [hdim] using hseed₀)
      (by simpa only [hdim] using hcompact)
  have hγact' : lRegularizedAction S T γ 0 v < 3 * v := by simpa only [hdim] using hγact
  obtain ⟨η, hη, hη0, hηK, hηact, hmem, hcost, hmin⟩ :=
    H.exists_regularizedCost_spatial_minimum_of_compact_action_sublevel
      first last hle f hf hinj K hK hcross le_rfl hv
      (by simpa only [zero_pow two_ne_zero, sub_zero] using hupper) hlower S hS J hJ hclock
      (fun t ht => hreg t ⟨ht.1.le, ht.2⟩) hsmooth hmetric hscalar
      x γ hγ hγ0 hγact' (hconf first le_rfl hle v ⟨hv, le_rfl⟩ hlower)
  exact ⟨η, hη, hη0, hηK, hηact.trans_lt hγact', hmem, hcost, hmin⟩

theorem exists_regularizedCost_spatial_minimum_of_uniform_history_escape_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc 0 v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ico 0 v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo 0 v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (hguard : 6 * v ^ 2 + (4 * B / 3) * v ^ 4 ≤ μ * r ^ 2) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
      MapsTo η (Icc 0 v) K ∧ lRegularizedAction S T η 0 v < 3 * v ∧
      (lRegularizedAction S T η 0 v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B 0 v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B 0 v (f ⟨last, hle, le_rfl⟩ x) q := by
  apply H.exists_regularizedCost_spatial_minimum_of_compact_history_action_sublevels
    first last hle f hf hinj K hK hcross hv hupper hlower S hS J hJ hclock hreg hsmooth
    B hmetric hscalar x
  intro i hfi hil b hb hphysical α hα hint hpole hnode hact
  let fb := fun (j : H.StageInterval i last) => f ⟨j.val, hfi.trans j.property.1, j.property.2⟩
  let hfb := fun (j : H.StageInterval i last) => hf ⟨j.val, hfi.trans j.property.1, j.property.2⟩
  have hend (j : Fin (H.eventCount + 1)) :
      H.regularizedStageEnd T b j ≤ H.regularizedStageEnd T v j :=
    H.regularizedStageEnd_monotoneOn T j hb.1.le hv.le hb.2
  apply H.mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt i last hil fb hfb
    (fun j => hinj _) K hK (fun k hki hkl z => hcross k (hfi.trans hki) hkl z)
    le_rfl hb.1.le
    (by simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from
        ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩))
    hphysical S g hμ hr
    (fun j t ht => hmetric ⟨j.val, hfi.trans j.property.1, j.property.2⟩ t
      ⟨ht.1, ht.2.trans_le (hend j.val)⟩)
    (fun t ht => hcompare t ⟨ht.1, ht.2.trans_le hb.2⟩) α hα hint
    (fun j t ht => hscalar ⟨j.val, hfi.trans j.property.1, j.property.2⟩ t
      ⟨ht.1, ht.2.trans_le (hend j.val)⟩ (α j t)) x hx hfront hpole hnode
  have hbarrier : 3 * b ≤ μ * r ^ 2 / (2 * b) - (2 * B / 3) * b ^ 3 := by
    apply linear_le_inverse_cubic_barrier (by norm_num : (0 : ℝ) ≤ 3) hB hb.1 hb.2
    simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using hguard
  simpa only [sub_zero, zero_pow (by norm_num : 3 ≠ 0)] using hact.trans_le hbarrier

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem lowerSemicontinuous_truncated_regularizedSpatialCost
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B A : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    LowerSemicontinuous (fun v => (min (H.regularizedSpatialCost t B p v) (A : WithTop ℝ)).untopD 0) := by
  let f : WithTop ℝ → ℝ := fun x => (min x (A : WithTop ℝ)).untopD 0
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hmin : min x (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    exact (WithTop.tendsto_untopD 0 hmin).comp
      (continuousAt_id.min continuousAt_const)
  have hfmono : Monotone f := by
    intro x y hxy
    have hminx : min x (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hminy : min y (A : WithTop ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    change (min x (A : WithTop ℝ)).untopD 0 ≤ (min y (A : WithTop ℝ)).untopD 0
    have hbound := min_le_min_right (A : WithTop ℝ) hxy
    lift min x (A : WithTop ℝ) to ℝ using hminx with xx hxx
    lift min y (A : WithTop ℝ) to ℝ using hminy with yy hyy
    simp only [WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp hbound
  exact hfcont.comp_lowerSemicontinuous (H.lowerSemicontinuous_regularizedSpatialCost t B p hfloor) hfmono

theorem regularizedSpatialCost_scaled_sub_sq_le_initial_of_liminf_slope_right_nonpos
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B A : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    {r a b : ℝ} (hball : H.isParabolicallyRmControlledBall t p r)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.sqrt t.val) (har : a ≤ r / 2)
    (hA : 3 * b ≤ A)
    (hslope :
      let C : ℝ → WithTop ℝ := fun v => H.regularizedSpatialCost t B p
        (Set.projIcc 0 (Real.sqrt t.val) (Real.sqrt_nonneg _) v)
      let F : ℝ → ℝ := fun v => 2 * v * (min (C v) (A : WithTop ℝ)).untopD 0 - 6 * v ^ 2
      ∀ v ∈ Ico a b, F v < 0 → ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[>] v, slope F v z < ε) :
    ∀ v : Icc (0 : ℝ) (Real.sqrt t.val), v.val ∈ Icc a b →
      H.regularizedSpatialCost t B p v ≠ ⊤ ∧
        2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 ≤
          2 * a * (H.regularizedSpatialCost t B p ⟨a, ha.le, hab.trans hb⟩).untopD 0 - 6 * a ^ 2 ∧
        2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 < 0 := by
  let C : ℝ → WithTop ℝ := fun v => H.regularizedSpatialCost t B p
    (Set.projIcc 0 (Real.sqrt t.val) (Real.sqrt_nonneg _) v)
  let F : ℝ → ℝ := fun v => 2 * v * (min (C v) (A : WithTop ℝ)).untopD 0 - 6 * v ^ 2
  have hC (v : Icc (0 : ℝ) (Real.sqrt t.val)) : C v.val = H.regularizedSpatialCost t B p v := by
    dsimp only [C]
    rw [Set.projIcc_of_mem _ v.property]
  have hcap : LowerSemicontinuous (fun v : ℝ => (min (C v) (A : WithTop ℝ)).untopD 0) :=
    (H.lowerSemicontinuous_truncated_regularizedSpatialCost t B A p hfloor).comp continuous_projIcc
  have hFlsc : LowerSemicontinuousOn F (Icc a b) := by
    intro v hv
    have hp : 0 < 2 * v := by linarith [hv.1]
    have hprod := LowerSemicontinuousAt.mul_continuousAt_of_pos (hcap v)
      (continuousAt_const.mul continuousAt_id) hp
    have hpoly : ContinuousAt (fun v : ℝ => -(6 * v ^ 2)) v := by fun_prop
    simpa only [F, sub_eq_add_neg, Pi.mul_apply, id_eq, mul_comm] using
      (hprod.add hpoly.lowerSemicontinuousAt).lowerSemicontinuousWithinAt (Icc a b)
  let va : Icc (0 : ℝ) (Real.sqrt t.val) := ⟨a, ha.le, hab.trans hb⟩
  obtain ⟨hafinite, haneg⟩ := H.regularizedSpatialCost_ne_top_and_scaled_sub_sq_neg_of_parabolicallyRmControlledBall
    t B p hball hfloor va ha har
  have hFneg : F a < 0 := by
    have hCa : C a = H.regularizedSpatialCost t B p va := hC va
    dsimp only [F]
    rw [hCa]
    lift H.regularizedSpatialCost t B p va to ℝ using hafinite with m hm
    simp only [WithTop.untopD_coe] at haneg
    simp only [← WithTop.coe_min, WithTop.untopD_coe]
    have hmul := mul_le_mul_of_nonneg_left (min_le_left m A) (by positivity : 0 ≤ 2 * a)
    change 2 * a * m - 6 * a ^ 2 < 0 at haneg
    linarith only [hmul, haneg]
  have hcostA (v : ℝ) (hv : 0 < v) (hvb : v ≤ b) (hFv : F v < 0) :
      C v < (A : WithTop ℝ) := by
    by_contra hn
    have hge : (A : WithTop ℝ) ≤ C v := le_of_not_gt hn
    dsimp only [F] at hFv
    rw [min_eq_right hge, WithTop.untopD_coe] at hFv
    have hAv : 3 * v ≤ A := (mul_le_mul_of_nonneg_left hvb (by norm_num : (0 : ℝ) ≤ 3)).trans hA
    have hv2 : 0 ≤ 2 * v := by linarith only [hv]
    have hA3 : 0 ≤ A - 3 * v := by linarith only [hAv]
    have hnonneg : 0 ≤ 2 * v * (A - 3 * v) := mul_nonneg hv2 hA3
    have hEq : 2 * v * A - 6 * v ^ 2 = 2 * v * (A - 3 * v) := by ring
    rw [hEq] at hFv
    exact (not_lt_of_ge hnonneg) hFv
  have hmon := DifferentialGeometry.le_initial_of_lowerSemicontinuousOn_of_liminf_slope_right_nonpos
    hFlsc hFneg hslope
  have hFa : F a = 2 * a * (H.regularizedSpatialCost t B p va).untopD 0 - 6 * a ^ 2 := by
    dsimp only [F]
    rw [min_eq_left (hcostA a ha hab hFneg).le, hC va]
  intro v hv
  have hvpos : 0 < v.val := ha.trans_le hv.1
  have hFv : F v.val < 0 := (hmon v.val hv).trans_lt hFneg
  have hvA := hcostA v.val hvpos hv.2 hFv
  have hfinite : C v.val ≠ ⊤ := ne_top_of_lt hvA
  have hFvalue : F v.val = 2 * v.val * (H.regularizedSpatialCost t B p v).untopD 0 - 6 * v.val ^ 2 := by
    dsimp only [F]
    rw [min_eq_left hvA.le, hC v]
  refine ⟨by rwa [hC v] at hfinite, ?_, by rwa [hFvalue] at hFv⟩
  simpa only [hFvalue, hFa] using hmon v.val hv

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
