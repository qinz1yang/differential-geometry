import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate4OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitRel3OCL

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (zero : ZSP02SmoothExit74 S)
  (P : ClosedStageGeometry (S.goodCut B hT hεr) zero) (hK : 5 ≤ K)

def slimExitOf3 : SlimExit74 P.A P.cut :=
  Classical.choose (S.exists_slimExit_rel3 B hT hεr zero P hK)

local notation "Xc" => S.slimExitOf3 B hT hεr zero P hK

theorem slimExitOf3_rel3 :
      (∀ k : Fin (S.chain.slimD₃ hεr).m, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = (S.chain.slimD₃ hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit74 P.A.zero P.A.cusp, (Xc).exit jx = .sphereArc a ∧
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
          (∃ a : TorusArcExit74 P.A.zero P.A.cusp, (Xc).exit jx = .torusArc a ∧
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
      ∀ j : Fin (S.chain.slimD₃ hεr).l, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = range ((S.chain.slimD₃ hεr).loop j) ∧
        ((∃ l : SphereLoopExit74 W, (Xc).exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t) ∨
          (∃ l : TorusLoopExit74 W, (Xc).exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap ⁻¹'
              range ((S.chain.slimD₃ hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap (M.ψ.symm y) = (S.chain.slimD₃ hεr).loop j t)) :=
  by
    unfold slimExitOf3
    exact Classical.choose_spec (S.exists_slimExit_rel3 B hT hεr zero P hK)

end At

section AtZ

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)

abbrev slimExitAt3 :
    SlimExit74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut :=
  S.slimExitOf3 B hT hεr (S.zsp02SmoothExit74 hεr) (S.stagesAtZ B hT hεr A) hK

end AtZ

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
