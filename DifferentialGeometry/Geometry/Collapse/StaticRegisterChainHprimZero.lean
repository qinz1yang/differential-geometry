module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore
public import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeZeroFaceExplicit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem zero_label_data
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (e : Rw.edge.EdgeEnd) (i : Fin zero.rows.count)
    (Fm : ModelBoundaryFace (zero.rows.piece i))
    (hdisk : Rw.edge.disk e.1 ⊆ (zero.rows.piece i).map '' Fm.1) :
    ∃ (k : S.ZeroCentreIndex) (z : Rw.edge.source), Rw.edge.proj z = e.1 ∧
      M.ψ.symm z.1 ∈ frontier (S.zeroDomain k) ∧
      ∀ x ∈ (zero.rows.near i : Set W.Carrier),
        zero.rows.ratio i x = S.zero k (M.ψ.symm x) := by
  obtain ⟨σ, hσ⟩ := zero.link
  obtain ⟨x₀, hx₀⟩ := Rw.disk_nonempty e.1
  have hx₀m := hdisk hx₀
  obtain ⟨z, ⟨hzc, -⟩, rfl⟩ := hx₀
  have hbd : (z : W.Carrier) ∈ pieceBoundary (zero.rows.piece i) := by
    obtain ⟨p, hp, hpx⟩ := hx₀m
    exact ⟨p, Fm.subset hp, hpx⟩
  rw [(hσ i).2.1] at hbd
  obtain ⟨y, hy, hyz⟩ := hbd
  have hyz' : M.ψ.symm (z : W.Carrier) = y := by
    rw [← hyz]
    exact M.ψ.toEquiv.symm_apply_apply y
  exact ⟨σ i, z, hzc, hyz' ▸ hy, (hσ i).2.2.2.2.1⟩

theorem zero_smooth
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (k : S.ZeroCentreIndex) (c₀ : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (z : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source)
    (hzc : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).proj z = c₀)
    (hy : M.ψ.symm z.1 ∈ frontier (S.zeroDomain k)) :
    let _ := A.edgeChartedSpace1
    ∃ U₀ : TopologicalSpace.Opens (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base, c₀ ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c => zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
        (S.edgeVal B hT hεr A zero F c)) U₀ := by
  intro _
  have hv := (S.chain.toStageChainWithPlanes.zero_face_ratio_aux hεr k hy).1
  let marker : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
  let Nset : Set S.blockSpace := {w | (w marker).snd ≠ 0}
  have hNo : IsOpen Nset :=
    (isClosed_singleton.isOpen_compl).preimage
      (blockMarkerCLM (V := fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2)) marker).continuous
  have hev := S.contMDiff_edgeVal B hT hεr A zero F
  refine ⟨⟨{c | S.edgeVal B hT hεr A zero F c ∈ Nset}, hNo.preimage hev.continuous⟩, ?_, ?_⟩
  · change (S.edgeVal B hT hεr A zero F c₀ marker).snd ≠ 0
    have hmarker : (S.edgeVal B hT hεr A zero F c₀ marker).snd =
        (S.chain.toChain.E (M.ψ.symm z.1) marker).snd := by
      calc
        (S.edgeVal B hT hεr A zero F c₀ marker).snd =
            (S.edgeVal B hT hεr A zero F
              ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
                (S.closedStagesAt B hT hεr A zero).cut F).proj z) marker).snd :=
          congrArg (fun c => (S.edgeVal B hT hεr A zero F c marker).snd) hzc.symm
        _ = (S.chain.toStageChainWithPlanes.edgeBlockProj (M.ψ.symm z.1) marker).snd :=
          congrArg (fun w : S.blockSpace => (w marker).snd)
            (S.edgeVal_proj B hT hεr A zero F z)
        _ = (S.chain.toChain.E (M.ψ.symm z.1) marker).snd :=
          congrArg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) => w.snd)
            (gafStageQ_starProjection_zeroTag S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections 1 k
              (S.chain.toChain.E (M.ψ.symm z.1)))
    exact hmarker.symm ▸ hv.ne'
  · have hg : ContDiffOn ℝ ∞ (zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k) Nset :=
      fun w hw => (zero_base_function_smooth marker w hw).contDiffWithinAt
    exact hg.contMDiffOn.comp hev.contMDiffOn (fun c hc => hc)

theorem zero_eq_coordinate_ratio (k : S.ZeroCentreIndex) (z : M.X) :
    S.zero k z = ((S.chain.toChain.E z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).fst :
        EuclideanSpace ℝ (Fin 2)) 0 /
        (S.chain.toChain.E z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).snd - 2 / 5 := S.zero_eq_ratio k z

theorem zero_eq_baseFun_comp (k : S.ZeroCentreIndex) (z : M.X) :
    zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
      (S.chain.toStageChainWithPlanes.edgeBlockProj z) = S.zero k z := by
  have h := S.chain.toStageChainWithPlanes.zeroBaseComp_eq k z
  rw [S.zero_eq_coordinate_ratio k z]
  exact h

theorem zero_eq
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (k : S.ZeroCentreIndex) (x : W.Carrier) (hx : x ∈ (edgeBundleOfCut
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    S.zero k (M.ψ.symm x) = zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
      (S.edgeVal B hT hεr A zero F ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).proj ⟨x, hx⟩)) := by
  rw [S.edgeVal_proj B hT hεr A zero F ⟨x, hx⟩]
  exact (S.zero_eq_baseFun_comp k (M.ψ.symm x)).symm

theorem exists_zeroEq
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (e : Rw.edge.EdgeEnd) (i : Fin zero.rows.count)
    (Fm : ModelBoundaryFace (zero.rows.piece i))
    (hdisk : Rw.edge.disk e.1 ⊆ (zero.rows.piece i).map '' Fm.1) :
    let _ := A.edgeChartedSpace1
    ∃ (b : Rw.edge.Base → ℝ) (U₀ : TopologicalSpace.Opens Rw.edge.Base), e.1 ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀ ∧
      ∀ x (hx : x ∈ Rw.edge.source), x ∈ (zero.rows.near i : Set W.Carrier) →
        zero.rows.ratio i x = b (Rw.edge.proj ⟨x, hx⟩) := by
  intro _
  obtain ⟨k, z, hzc, hy, hbuf⟩ := S.zero_label_data B hT hεr A zero Rw e i Fm hdisk
  obtain ⟨U₀, heU, hsm⟩ := S.zero_smooth B hT hεr A zero Rw.edgeFacts k e.1 z hzc hy
  refine ⟨fun c => zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
    (S.edgeVal B hT hεr A zero Rw.edgeFacts c), U₀, heU, hsm, fun x hx hn => ?_⟩
  rw [hbuf x hn]
  exact S.zero_eq B hT hεr A zero Rw.edgeFacts k x hx

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
