module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitExistence
public import DifferentialGeometry.Geometry.Collapse.SlimEndFunctionFibre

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero)

theorem exists_slimExit_endFibreConst (hK : 5 ≤ K) :
    ∃ Xe : SlimExit P.A P.cut, ∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin Xe.count,
      (P.comp (Xe.componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
      ((∃ a : SphereArcExit P.A.zero P.A.cusp, Xe.exit jx = .sphereArc a ∧
          ∀ b : Bool, a.ends.kind b = none → ∀ y ∈ (a.ends.near b : Set W.Carrier),
            ∀ y' ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) = S.chain.slimMap (M.ψ.symm y') →
                a.ends.fn b y = a.ends.fn b y') ∨
        (∃ a : TorusArcExit P.A.zero P.A.cusp, Xe.exit jx = .torusArc a ∧
          ∀ b : Bool, a.ends.kind b = none → ∀ y ∈ (a.ends.near b : Set W.Carrier),
            ∀ y' ∈ (a.ends.near b : Set W.Carrier),
              S.chain.slimMap (M.ψ.symm y) = S.chain.slimMap (M.ψ.symm y') →
                a.ends.fn b y = a.ends.fn b y')) := by
  obtain ⟨Xe, harc, -⟩ := S.exists_slimExit_rel2 B hT hεr zero P hK
  refine ⟨Xe, fun k => ?_⟩
  obtain ⟨jx, hjx, h⟩ := harc k
  refine ⟨jx, hjx, ?_⟩
  rcases h with ⟨a, ha, -, -, hend⟩ | ⟨a, ha, -, -, hend⟩
  · refine Or.inl ⟨a, ha, fun b hb y hy y' hy' hf => ?_⟩
    obtain ⟨Ne, e, -, -, -, hfe⟩ := hend b hb
    exact endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
      (N := (a.ends.near b : Set W.Carrier)) hfe hy hy' hf
  · refine Or.inr ⟨a, ha, fun b hb y hy y' hy' hf => ?_⟩
    obtain ⟨Ne, e, -, -, -, hfe⟩ := hend b hb
    exact endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
      (N := (a.ends.near b : Set W.Carrier)) hfe hy hy' hf

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
