module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimArcExits
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopExitsOfDiffeo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.StageChainSlimLoopCircle
public import DifferentialGeometry.Topology.Manifold.Submersion.CircleFiber
public import DifferentialGeometry.Geometry.Collapse.SlimZeroEndFace
public import DifferentialGeometry.Geometry.Collapse.SlimExitOfPieces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe v w

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero)

theorem exists_slimExit_rel (hK : 5 ≤ K) :
    ∃ Xe : SlimExit P.A P.cut,
      (∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin Xe.count,
        (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∨
          (∃ a : TorusArcExit P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
            (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃ hεr).arc k z.2) ∧
            ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
              {(S.chain.slimD₃ hεr).arc k (iccEnd b)})))) ∧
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
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t)) := by
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
  have hdD := S.goodCut_D₃_bdry B hT hεr
  have hDreg := S.goodCut_D₃_reg B hT hεr
  refine exists_slimExit_of_exits P.slim_ident (S.chain.slimD₃ hεr) P.comp P.comp_eq
    (fun k x => (∃ a : SphereArcExit P.A.zero P.A.cusp, x = .sphereArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})) ∨
      (∃ a : TorusArcExit P.A.zero P.A.cusp, x = .torusArc a ∧
        (∀ z, S.chain.slimMap (M.ψ.symm (a.F z)) = (S.chain.slimD₃ hεr).arc k z.2) ∧
        ∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap ⁻¹'
          {(S.chain.slimD₃ hεr).arc k (iccEnd b)})))
    (fun j x => (∃ l : SphereLoopExit W, x = .sphereLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
      (∃ l : TorusLoopExit W, x = .torusLoop l ∧
        l.region.O = M.ψ '' (S.chain.slimMap ⁻¹' range ((S.chain.slimD₃ hεr).loop j)) ∧
        ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
          S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t))
    (fun k => ?_) (fun j => ?_)
  · obtain ⟨x, hx, hrel⟩ := S.chain.exists_slimArcExit hεr hK M.ψ M.boundary_empty
      (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF hDreg hdD
      (fun y hy hs hne => S.zero_end_face zero hεr hy hs hne) k
    exact ⟨x, hx, hrel⟩
  · obtain ⟨x, hx, hrel⟩ := S.chain.exists_slimLoopExitWithCoordinates hK M.ψ M.boundary_empty
      (S.chain.slimD₃ hεr) j
    exact ⟨x, hx, hrel⟩

theorem nonempty_slimExit (hK : 5 ≤ K) : Nonempty (SlimExit P.A P.cut) :=
  (S.exists_slimExit_rel B hT hεr zero P hK).elim fun Xe _ => ⟨Xe⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
