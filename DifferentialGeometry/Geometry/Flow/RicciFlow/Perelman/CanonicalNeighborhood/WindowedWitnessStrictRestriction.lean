module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessRestriction
public import DifferentialGeometry.Geometry.Neck.PartialDiffeomorphTransport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.Topology.Manifold.Background
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.mono_of_regular_strict_of_lt
    (hS : IsSolutionOn S D) {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t) (hde : delta < eps) (he : eps < 1)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf
          ((W.monoOfRegular hS hde.le he hreg).model.S.metric 0)
          (W.monoOfRegular hS hde.le he hreg).model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a ((W.monoOfRegular hS hde.le he hreg).comparison.jet b s)
          ((W.monoOfRegular hS hde.le he hreg).model.S.metric s)
          ((W.monoOfRegular hS hde.le he hreg).model.S.metric s) y < eps := by
  intro a b hab s hs y hy
  have ht : s ∈ Icc (-modelDepth delta) 0 :=
    ⟨(neg_le_neg (modelDepth_anti W.eps_pos hde.le)).trans hs.1, hs.2⟩
  have hy' := riemannianClosedBallOf_mono (W.model.S.metric 0) W.model.basepoint
    (modelRadius_anti W.eps_pos hde.le) hy
  exact (W.comparison.close a b (hab.trans (modelOrder_anti W.eps_pos hde.le)) s ht y
    hy').trans_lt hde

theorem WindowedModelWitness.exists_strict_of_lt
    (hS : IsSolutionOn S D) {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t) (hde : delta < eps) (he : eps < 1)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    ∃ W' : WindowedModelWitness eps kappa S D x t,
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint
            (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps :=
  ⟨W.monoOfRegular hS hde.le he hreg, W.mono_of_regular_strict_of_lt hS hde he hreg⟩

omit [T2Space M] in
theorem WindowedModelWitness.window_subset_regular_of_lt
    {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t) (hde : delta < eps)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (ht : t ∈ D.regular) :
    Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular := by
  intro s hs
  rcases hs.2.eq_or_lt with heq | hlt
  · exact heq ▸ ht
  have hR := W.scalar_pos
  have heps : 0 < eps := W.eps_pos.trans hde
  set R := S.scalar t x
  have hinv : eps⁻¹ < delta⁻¹ := (inv_lt_inv₀ heps W.eps_pos).mpr hde
  have h1 : -(eps * R)⁻¹ ≤ s - t := by linarith [hs.1]
  have h2 : (eps * R)⁻¹ * R = eps⁻¹ := by field_simp
  have h3 : -eps⁻¹ ≤ (s - t) * R := by
    have := mul_le_mul_of_nonneg_right h1 hR.le
    linarith
  have h4 : (s - t) * R < 0 := mul_neg_of_neg_of_pos (by linarith) hR
  have hmem := hreg ((s - t) * R) ⟨by simp only [modelDepth]; linarith, h4⟩
  have hpt : parabolicTime t R ((s - t) * R) = s := by
    simp only [parabolicTime]
    field_simp
    ring
  rwa [hpt] at hmem

theorem orientedWitness_exists_strict_of_lt
    (hS : IsSolutionOn S D) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta < eps) (he : eps < 1) {x : M} {t : ℝ}
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0, parabolicTime t (S.scalar t x) s ∈ D.regular)
    (hw : OrientedWitness S D o delta kappa x t) :
    ∃ W' : WindowedModelWitness eps kappa S D x t,
      (∃ oN : TangentOrientationSection W'.model.M,
        ∀ y ∈ W'.embedding.source,
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W'.embedding y),
            PreservesTangentOrientationAt oN o W'.embedding y hf) ∧
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint
            (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps := by
  obtain ⟨W, oN, hO⟩ := hw
  exact ⟨W.monoOfRegular hS hde.le he hreg, ⟨oN, hO⟩,
    W.mono_of_regular_strict_of_lt hS hde he hreg⟩

section RestrictOpen

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.mfderiv_eq_of_coe_eqOn {N : Type*} [TopologicalSpace N]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] {U : TopologicalSpace.Opens M}
    (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N U ∞) (Φ : N → M)
    (hF : ∀ z ∈ F.source, (F z : M) = Φ z) {y : N} (hy : y ∈ F.source) :
    mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y := by
  have hlocal : (fun z => (F z : M)) =ᶠ[𝓝 y] Φ :=
    Filter.eventuallyEq_of_mem (F.open_source.mem_nhds hy) hF
  exact (DifferentialGeometry.mfderiv_subtypeVal_comp (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F y).symm.trans
    hlocal.mfderiv_eq

omit [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.trans_subtypeVal_symm_preservesTangentOrientationAt
    {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
    (U : TopologicalSpace.Opens M) (x : U) (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (o : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (hO : ∀ y ∈ Φ.source, ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y),
      PreservesTangentOrientationAt oN o Φ y hf) :
    ∀ y ∈ (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm).source,
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
        (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) y),
        PreservesTangentOrientationAt oN (o.restrictOpen U)
          (Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
            (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm) y hf := by
  intro y hy
  have hy' := (trans_subtypeVal_symm_source U x Φ).le hy
  obtain ⟨hf, hpres⟩ := hO y hy'.1
  have hder := trans_subtypeVal_symm_mfderiv U x Φ hy
  refine ⟨hder.symm ▸ hf, ?_⟩
  have hc := trans_subtypeVal_symm_coe U x Φ hy'.2
  unfold PreservesTangentOrientationAt at hpres ⊢
  rw [TangentOrientationSection.restrictOpen_orientation]
  convert hpres using 2
  rw [hc]
  apply Iff.of_eq
  congr 3
  ext v
  exact DFunLike.congr_fun hder v

variable {U : TopologicalSpace.Opens M} {x : U}

variable [SigmaCompactSpace U] {eps kappa t : ℝ}

def WindowedModelWitness.toRestrictOpen
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    WindowedModelWitness eps kappa (solutionOnRestrictOpen S U) D x t := by
  let F := W.embedding.trans
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm
  have hsc : (solutionOnRestrictOpen S U).scalar t x = S.scalar t x.val :=
    scalar_restrictOpen S U t x
  have hQ : 0 < (solutionOnRestrictOpen S U).scalar t x := by rw [hsc]; exact W.scalar_pos
  have hmetric (v : ℝ) :
      rescaledMetric (solutionOnRestrictOpen S U) t ((solutionOnRestrictOpen S U).scalar t x)
        hQ v = (rescaledMetric S t (S.scalar t x.val) W.scalar_pos v).restrictOpen U := by
    simp only [hsc]
    apply SmoothRiemannianMetric.ext_inner
    intro y V Z
    change (S.scalar t x.val) *
      ((S.metric (parabolicTime t (S.scalar t x.val) v)).restrictOpen U).inner y V Z = _
    rfl
  have hbuf : riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ F.source := by
    intro y hy
    rw [trans_subtypeVal_symm_source U x]
    exact ⟨W.buffered_ball hy, hU ⟨y, hy, rfl⟩⟩
  have hball : riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps) ⊆ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hbase : W.embedding W.model.basepoint ∈ (U : Set M) := by rw [W.base_map]; exact x.2
  refine
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := W.time_mem
      scalar_pos := hQ
      window_mem := by simpa only [hsc] using W.window_mem
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := F
      buffered_ball := hbuf
      base_map := Subtype.ext ((trans_subtypeVal_symm_coe U x W.embedding hbase).trans W.base_map)
      comparison :=
        { pullback := W.comparison.pullback
          pullback_eq := ?_
          jet := W.comparison.jet
          jet_zero := W.comparison.jet_zero
          jet_succ := W.comparison.jet_succ
          equivalence := W.comparison.equivalence
          close := W.comparison.close }
      source_capture := ?_ }
  · intro v y hy V
    rw [W.comparison.pullback_eq v y hy V, hmetric, SmoothRiemannianMetric.restrictOpen_inner,
      trans_subtypeVal_symm_mfderiv U x W.embedding (hbuf (hball hy)),
      trans_subtypeVal_symm_coe U x W.embedding (hU ⟨y, hball hy, rfl⟩)]
    rfl
  · intro z hz
    rw [hmetric] at hz
    have hz' : z.val ∈ riemannianBallOf (rescaledMetric S t (S.scalar t x.val) W.scalar_pos 0)
        x.val (modelRadius eps - 1) :=
      (DifferentialGeometry.riemannianEDistOf_le_restrictOpen _ U x z).trans_lt hz
    obtain ⟨w, hw, hweq⟩ := W.source_capture hz'
    have hwU : W.embedding w ∈ (U : Set M) := hweq ▸ z.2
    refine ⟨w, ?_, Subtype.ext ((trans_subtypeVal_symm_coe U x W.embedding hwU).trans hweq)⟩
    rw [trans_subtypeVal_symm_source U x]
    exact ⟨hw, hwU⟩

omit [SigmaCompactSpace ↥U] in
@[simp] theorem WindowedModelWitness.toRestrictOpen_model
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    (W.toRestrictOpen hU).model = W.model := rfl

omit [SigmaCompactSpace ↥U] in
theorem WindowedModelWitness.toRestrictOpen_embedding
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M)) :
    (W.toRestrictOpen hU).embedding = W.embedding.trans
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩).symm := rfl

omit [SigmaCompactSpace ↥U] in
theorem WindowedModelWitness.toRestrictOpen_strict
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < eps) :
    ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf ((W.toRestrictOpen hU).model.S.metric 0)
          (W.toRestrictOpen hU).model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a ((W.toRestrictOpen hU).comparison.jet b s)
          ((W.toRestrictOpen hU).model.S.metric s)
          ((W.toRestrictOpen hU).model.S.metric s) y < eps :=
  hstrict

omit [SigmaCompactSpace ↥U] in
theorem WindowedModelWitness.toRestrictOpen_preservesTangentOrientationAt
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source,
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
        PreservesTangentOrientationAt oN o W.embedding y hf) :
    ∀ y ∈ (W.toRestrictOpen hU).embedding.source,
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W.toRestrictOpen hU).embedding y),
        PreservesTangentOrientationAt oN (o.restrictOpen U) (W.toRestrictOpen hU).embedding y
          hf := by
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.trans_subtypeVal_symm_preservesTangentOrientationAt (N := W.model.M)
    U x W.embedding o oN hO

omit [SigmaCompactSpace ↥U] in
theorem WindowedModelWitness.orientedWitness_toRestrictOpen
    (W : WindowedModelWitness eps kappa S D x.val t)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps + 1) ⊆ (U : Set M))
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source,
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
        PreservesTangentOrientationAt oN o W.embedding y hf) :
    OrientedWitness (solutionOnRestrictOpen S U) D (o.restrictOpen U) eps kappa x t :=
  ⟨W.toRestrictOpen hU, oN, W.toRestrictOpen_preservesTangentOrientationAt hU o oN hO⟩

end RestrictOpen

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
