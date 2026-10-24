import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
import DifferentialGeometry.Geometry.Metric.UniversalCover.Distance
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

private local instance universalCoverNoncollapseMeasurable : MeasurableSpace M := borel M
private local instance universalCoverNoncollapseBorel : BorelSpace M := ⟨rfl⟩
private local instance universalCoverNoncollapseLiftMeasurable :
    MeasurableSpace (UniversalCover M) := borel (UniversalCover M)
private local instance universalCoverNoncollapseLiftBorel :
    BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance universalCoverNoncollapseC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance universalCoverNoncollapseLiftC1 :
    IsManifold I 1 (UniversalCover M) := IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [SemilocallySimplyConnectedSpace M] [Inhabited M] in
private theorem universalCoverNoncollapseSecondCountable
    (I : ModelWithCorners ℝ E H) : SecondCountableTopology M := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

private theorem universalCover_volume_image_le_geometry
    [SecondCountableTopology M] (g : SmoothRiemannianMetric I M)
    (U : Set (UniversalCover M)) (hU : IsOpen U) :
    riemannianVolumeMeasure (I := I) (M := M) g
        ((UniversalCover.proj : UniversalCover M → M) '' U) ≤
      riemannianVolumeMeasure (I := I) (M := UniversalCover M)
        (UniversalCover.liftedMetric (I := I) g) U := by
  classical
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : LocallyPathConnectedSpace (UniversalCover M) :=
    ChartedSpace.locallyPathConnectedSpace H (UniversalCover M)
  let _ : SecondCountableTopology (UniversalCover M) :=
    ChartedSpace.secondCountable_of_sigmaCompact H (UniversalCover M)
  let gX := UniversalCover.liftedMetric (I := I) g
  let μX := riemannianVolumeMeasure (I := I) (M := UniversalCover M) gX
  let μM := riemannianVolumeMeasure (I := I) (M := M) g
  let proj := UniversalCover.proj (X := M)
  have hloc : IsLocalHomeomorph proj :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      ((UniversalCover.proj_isCoveringMap (X := M)).isCoveringMapOn.isLocalHomeomorphOn)
  have hshrink : ∀ q : UniversalCover M,
      ∃ O : Set (UniversalCover M), IsOpen O ∧ q ∈ O ∧ Set.InjOn proj O := by
    intro q
    obtain ⟨e, hqe, heq⟩ := hloc q
    refine ⟨e.source, e.open_source, hqe, ?_⟩
    rw [heq]
    exact e.injOn
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis (α := UniversalCover M)
  have hcover : ∀ q ∈ U, ∃ n : ℕ, q ∈ b n ∧ Set.InjOn proj (b n) := by
    intro q hq
    obtain ⟨O, hOopen, hqO, hOinj⟩ := hshrink q
    obtain ⟨s, hs, hqs, hsub⟩ :=
      hb.exists_subset_of_mem_open (by exact ⟨hq, hqO⟩ : q ∈ U ∩ O) (hU.inter hOopen)
    obtain ⟨n, rfl⟩ := hs
    exact ⟨n, hqs, fun y hy z hz hyz => hOinj (hsub hy).2 (hsub hz).2 hyz⟩
  let S : ℕ → Set (UniversalCover M) :=
    fun n => if Set.InjOn proj (b n) then b n else ∅
  have hS_open : ∀ n, IsOpen (S n) := by
    intro n
    by_cases h : Set.InjOn proj (b n)
    · have hSn : S n = b n := by dsimp only [S]; rw [ite_eq_left h]
      rw [hSn]
      exact hb.isOpen (Set.mem_range_self n)
    · have hSn : S n = ∅ := by dsimp only [S]; rw [ite_eq_right h]
      rw [hSn]
      exact isOpen_empty
  have hS_inj : ∀ n, Set.InjOn proj (S n) := by
    intro n
    by_cases h : Set.InjOn proj (b n)
    · have hSn : S n = b n := by dsimp only [S]; rw [ite_eq_left h]
      rw [hSn]; exact h
    · have hSn : S n = ∅ := by dsimp only [S]; rw [ite_eq_right h]
      rw [hSn]; exact Set.injOn_empty (f := proj)
  have hS_cover : U ⊆ ⋃ n, S n := by
    intro q hq
    obtain ⟨n, hqn, hinj⟩ := hcover q hq
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hSn : S n = b n := by dsimp only [S]; rw [ite_eq_left hinj]
    rw [hSn]; exact hqn
  let D : ℕ → Set (UniversalCover M) := fun n => S n \ ⋃ m < n, S m
  have hDS : ∀ n, D n ⊆ S n := fun n => Set.sdiff_subset
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n =>
    (hS_open n).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _)
      (fun m _ => (hS_open m).measurableSet))
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro m n hmn
    change Disjoint (D m) (D n)
    rw [Set.disjoint_left]
    intro q hqm hqn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have hmem : q ∈ ⋃ m < n, S m := Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hlt, hqm.1⟩⟩
      exact hqn.2 hmem
    · have hmem : q ∈ ⋃ n < m, S n := Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hlt, hqn.1⟩⟩
      exact hqm.2 hmem
  have hDU : U ⊆ ⋃ n, D n := by
    intro q hq
    have hex : ∃ n, q ∈ S n := Set.mem_iUnion.mp (hS_cover hq)
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_⟩
    refine ⟨Nat.find_spec hex, ?_⟩
    intro hmem
    obtain ⟨m, hmem'⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hm, hmq⟩ := Set.mem_iUnion.mp hmem'
    exact Nat.find_min hex hm hmq
  let A : ℕ → Set (UniversalCover M) := fun n => U ∩ D n
  have hAS : ∀ n, A n ⊆ S n := fun n => fun q hq => hDS n hq.2
  have hAD : ∀ n, A n ⊆ D n := fun n => Set.inter_subset_right
  have hAU : ∀ n, A n ⊆ U := fun n => Set.inter_subset_left
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    hU.measurableSet.inter (hD_meas n)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun m n hmn =>
    (hD_disj hmn).mono (hAD m) (hAD n)
  have hA_eq : U = ⋃ n, A n := by
    refine Set.Subset.antisymm ?_ ?_
    · intro q hq
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hDU hq)
      exact Set.mem_iUnion.mpr ⟨n, hq, hn⟩
    · intro q hq
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      exact (hAU n) hn
  have hkey : ∀ n, μX (A n) = μM (proj '' A n) := by
    intro n
    obtain ⟨Φ, hsrc, htgt, hcoe⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
        (I := I) (J := I) (f := proj) (S := S n) (hS_open n)
        ((UniversalCover.proj_localDiffeo (I := I) (M := M)).isLocalDiffeomorphOn (S n))
        (hS_inj n)
    let Φ₁ : PartialDiffeomorph I I (UniversalCover M) M 1 :=
      DifferentialGeometry.PartialDiffeomorph.ofLE Φ (by norm_num)
    have hsrc₁ : Φ₁.source = S n := hsrc
    have htgt₁ : Φ₁.target = proj '' S n := htgt
    have hcoe₁ : (Φ₁ : UniversalCover M → M) = proj := hcoe
    have hisom : ∀ x ∈ Φ₁.source, ∀ v w : TangentSpace I x,
        gX.inner x v w =
          g.inner (Φ₁ x) (mfderiv I I Φ₁ x v) (mfderiv I I Φ₁ x w) := by
      intro x _ v w
      have hd : mfderiv I I Φ₁ x = ContinuousLinearMap.id ℝ E := by
        rw [show (Φ₁ : UniversalCover M → M) = proj from hcoe₁]
        exact (UniversalCover.hasMFDerivAt_proj (I := I) (M := M) x).mfderiv
      have hcoe_x : Φ₁ x = proj x := congrFun hcoe₁ x
      change g.inner (proj x) v w =
        g.inner (Φ₁ x) (mfderiv I I Φ₁ x v) (mfderiv I I Φ₁ x w)
      rw [hcoe_x, hd]
      rfl
    have hvol := riemannianVolumeMeasure_partialIsometry (I := I) (J := I)
      gX g Φ₁ hisom
    have hAΦ : A n ⊆ Φ₁.source := by rw [hsrc₁]; exact hAS n
    have hsymm_meas : AEMeasurable (Φ₁.symm : M → UniversalCover M)
        (μM.restrict Φ₁.target) :=
      Φ₁.contMDiffOn_invFun.continuousOn.aemeasurable Φ₁.open_target.measurableSet
    have hset : ((Φ₁.symm : M → UniversalCover M) ⁻¹' A n) ∩ Φ₁.target = proj '' A n := by
      ext y
      constructor
      · rintro ⟨hyA, hyT⟩
        refine ⟨(Φ₁.symm : M → UniversalCover M) y, hyA, ?_⟩
        have hright : Φ₁.toPartialEquiv.toFun (Φ₁.toPartialEquiv.invFun y) = y :=
          Φ₁.toPartialEquiv.right_inv hyT
        calc proj ((Φ₁.symm : M → UniversalCover M) y)
            = Φ₁.toPartialEquiv.toFun (Φ₁.toPartialEquiv.invFun y) :=
              (congrFun hcoe₁ (Φ₁.toPartialEquiv.invFun y)).symm
          _ = y := hright
      · rintro ⟨q, hqA, rfl⟩
        have hqS : q ∈ S n := hAS n hqA
        have hqx : q ∈ Φ₁.source := by rw [hsrc₁]; exact hqS
        have hleft : Φ₁.toPartialEquiv.invFun (Φ₁.toPartialEquiv.toFun q) = q :=
          Φ₁.toPartialEquiv.left_inv hqx
        have hcoe_q : Φ₁.toPartialEquiv.toFun q = proj q := congrFun hcoe₁ q
        refine ⟨?_, ?_⟩
        · change Φ₁.toPartialEquiv.invFun (proj q) ∈ A n
          rw [← hcoe_q]
          rw [hleft]
          exact hqA
        · rw [htgt₁]
          exact ⟨q, hqS, rfl⟩
    calc μX (A n) = (μX.restrict Φ₁.source) (A n) := by
          rw [Measure.restrict_apply' Φ₁.open_source.measurableSet,
            Set.inter_eq_self_of_subset_left hAΦ]
      _ = (Measure.map (Φ₁.symm : M → UniversalCover M) (μM.restrict Φ₁.target)) (A n) := by
          rw [hvol]
      _ = (μM.restrict Φ₁.target) ((Φ₁.symm : M → UniversalCover M) ⁻¹' A n) :=
          Measure.map_apply_of_aemeasurable hsymm_meas (hA_meas n)
      _ = μM (proj '' A n) := by
          rw [Measure.restrict_apply' Φ₁.open_target.measurableSet, hset]
  calc μM (proj '' U) = μM (⋃ n, proj '' A n) := by
        rw [hA_eq, Set.image_iUnion]
    _ ≤ ∑' n, μM (proj '' A n) := measure_iUnion_le _
    _ = ∑' n, μX (A n) := tsum_congr fun n => (hkey n).symm
    _ = μX (⋃ n, A n) := (measure_iUnion hA_disj hA_meas).symm
    _ = μX U := by rw [← hA_eq]

theorem noncollapsed_universalCover
    (g : SmoothRiemannianMetric I M) (kappa : ℝ)
    (hnoncollapse : ∀ (p : M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) g p r,
        r ^ 4 * normSq0S (I := I) g y 4 (metricRm04At (I := I) g y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := M) g
          (riemannianBallOf (I := I) g p r))
    (x : UniversalCover M) (r : ℝ) (hr : 0 < r)
    (hcurvature : ∀ y ∈
      riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r,
      r ^ 4 * normSq0S (I := I) (UniversalCover.liftedMetric (I := I) g) y 4
        (metricRm04At (I := I) (UniversalCover.liftedMetric (I := I) g) y) ≤ 1) :
    let _ : SecondCountableTopology M := universalCoverNoncollapseSecondCountable (M := M) I
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := UniversalCover M)
        (UniversalCover.liftedMetric (I := I) g)
        (riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r) := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have himage := UniversalCover.image_riemannianBallOf_proj (I := I) (M := M) g x r
  have hbase : ∀ y ∈ riemannianBallOf (I := I) g (UniversalCover.proj x) r,
      r ^ 4 * normSq0S (I := I) g y 4 (metricRm04At (I := I) g y) ≤ 1 := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    simpa only [UniversalCover.normSq0S_metricRm04At_liftedMetric] using hcurvature y' hy'
  have hopen : IsOpen
      (riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r) :=
    isOpen_lt
      (continuous_riemannianEDist (I := I) (UniversalCover.liftedMetric (I := I) g) x)
      continuous_const
  have hvolume := universalCover_volume_image_le_geometry g
    (riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r) hopen
  rw [himage] at hvolume
  exact (hnoncollapse (UniversalCover.proj x) r hr hbase).trans hvolume

end DifferentialGeometry.Geometry.Comparison.Volume

end
