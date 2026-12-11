module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitExistence
public import DifferentialGeometry.Geometry.Collapse.SlimArcEndFreeEnds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.SlimBundle

public section

section SlimArcExitWithFreeEndCriterion

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.slim_arc_exit3
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) {W : CompactCarrier.{0}}
    (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W} {Cu : CuspCores W E}
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hz : ∀ y ∈ C.slimFacePoints,
      IsPreconnected (φ '' (C.slimMap ⁻¹' {y})) →
      (φ '' (C.slimMap ⁻¹' {y})).Nonempty →
      ∃ F : NeighbourFace Z Cu, φ '' (C.slimMap ⁻¹' {y}) = neighbourSet F)
    (k : Fin D₃.m) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∧
      ((∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧
          (∀ z, C.slimMap (φ.symm (a.F z)) = D₃.arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
              (e : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.slimMap (φ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (C.slimMap (φ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.slimMap (φ.symm (a.F z)) = D₃.arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
              (e : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.slimMap (φ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (C.slimMap (φ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints)) := by
  obtain ⟨hSD, -, -, -, -, -, hfz, -, hfp⟩ := C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  rcases C.slim_arc_product hK (D₃.toRegularEmbeddedArc k) with ⟨F₀, ⟨Wp⟩⟩ | ⟨F₀, ⟨Wp⟩⟩
  · obtain ⟨ends, hends⟩ := C.slim_arcEnds_of_product3 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp
      hz k Wp
    let a := SphereArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    refine ⟨.sphereArc a, (range_sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a)
      a.injective).trans (Collapse.wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inl ⟨a, rfl, fun z => ?_,
      fun b => Collapse.wholeSurfaceIntervalProduct_range_end_comp Wp φ b, fun b hb => ?_, fun b => (hends b).2⟩⟩
    · change C.slimMap (φ.symm (φ (Wp.map z))) = _
      rw [φ.symm_apply_apply]
      exact Wp.proj_eq z
    · obtain ⟨e, he, hfe⟩ := (hends b).1 hb
      exact ⟨univ, e, isOpen_univ, he.contDiffOn, fun y _ => mem_univ _, fun y _ => hfe y⟩
  · obtain ⟨ends, hends⟩ := C.slim_arcEnds_of_product3 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp
      hz k Wp
    let a := TorusArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    refine ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth (torusArc_bijective74 a)
      a.injective).trans (Collapse.wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inr ⟨a, rfl, fun z => ?_,
      fun b => Collapse.wholeSurfaceIntervalProduct_range_end_comp Wp φ b, fun b hb => ?_, fun b => (hends b).2⟩⟩
    · change C.slimMap (φ.symm (φ (Wp.map z))) = _
      rw [φ.symm_apply_apply]
      exact Wp.proj_eq z
    · obtain ⟨e, he, hfe⟩ := (hends b).1 hb
      exact ⟨univ, e, isOpen_univ, he.contDiffOn, fun y _ => mem_univ _, fun y _ => hfe y⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse
end
end SlimArcExitWithFreeEndCriterion

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : Collapse.ZeroDomainExit S)
  (P : Collapse.ClosedStageGeometry (S.goodCut hT hεr) zero)

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.exists_slimArcExit3 (hK : 5 ≤ K) (k : Fin (S.chain.slimD₃ hεr).m) :
    ∃ x : SlimPieceExit P.A.zero P.A.cusp,
      range x.piece.map = M.ψ '' (S.chain.slimMap ⁻¹'
        ((S.chain.slimD₃ hεr).arc k '' Icc 0 1)) ∧
      ((∃ a : SphereArcExit P.A.zero P.A.cusp, x = .sphereArc a ∧
          (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
            (S.chain.slimD₃ hεr).arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier),
                S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
        (∃ a : TorusArcExit P.A.zero P.A.cusp, x = .torusArc a ∧
          (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
            (S.chain.slimD₃ hεr).arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
            {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier),
                S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints)) := by
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
  exact S.chain.slim_arc_exit3 hεr hK M.ψ M.boundary_empty
    (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF
    (S.goodCut_D₃_reg hT hεr) (S.goodCut_D₃_bdry hT hεr)
    (fun y hy hs hne => S.zero_end_face zero hεr hy hs hne) k

theorem _root_.DifferentialGeometry.Geometry.Collapse.ClosedChainOrientedRowsSource.exists_slimExit_rel3 (hK : 5 ≤ K) :
    ∃ Xe : SlimExit P.A P.cut,
      (∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
          (∃ a : TorusArcExit P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints))) ∧
      ∀ j : Fin (S.chain.slimD₃ hεr).l, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = range ((S.chain.slimD₃ hεr).loop j) ∧
        ((∃ l : SphereLoopExit W, Xe.exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
          (∃ l : TorusLoopExit W, Xe.exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t)) :=
  Collapse.exists_slimExit_of_exits P.slim_ident (S.chain.slimD₃ hεr) P.comp P.comp_eq
    (fun k x => (∃ a : SphereArcExit P.A.zero P.A.cusp, x = .sphereArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
        (∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
            IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier),
              a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
        ∀ b : Bool, a.ends.kind b = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints) ∨
      (∃ a : TorusArcExit P.A.zero P.A.cusp, x = .torusArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∧
        (∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ),
            IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier),
              a.ends.fn b y = e (S.chain.slimMap (M.ψ.symm y))) ∧
        ∀ b : Bool, a.ends.kind b = none ↔
          (S.chain.slimD₃ hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints))
    (fun j x => (∃ l : SphereLoopExit W, x = .sphereLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
      (∃ l : TorusLoopExit W, x = .torusLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t))
    (fun k => S.exists_slimArcExit3 hT hεr zero P hK k)
    (fun j => S.exists_slimLoopExit hT hεr zero P hK j)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse
