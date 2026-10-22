import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGate4OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimExitRel3OCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (zero : ZSP02SmoothExit74 S)
  (P : ClosedStageGeometryU74 (S.goodCut_OCL B hT hεr) zero) (hK : 5 ≤ K)

def slimExitOf3_OCL : SlimExit74 P.A P.cut :=
  Classical.choose (S.exists_slimExit_rel3_OCL B hT hεr zero P hK)

local notation "Xc" => S.slimExitOf3_OCL B hT hεr zero P hK

theorem slimExitOf3_rel3_OCL :
      (∀ k : Fin (S.chain.slimD₃_OCL hεr).m, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = (S.chain.slimD₃_OCL hεr).arc k '' Icc 0 1 ∧
        ((∃ a : SphereArcExit74 P.A.zero P.A.cusp, (Xc).exit jx = .sphereArc a ∧
            (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace_R74) (e : S.blockSpace_R74 → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap_ZSP35 (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap_ZSP35 (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃_OCL hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints_ZSP35) ∨
          (∃ a : TorusArcExit74 P.A.zero P.A.cusp, (Xc).exit jx = .torusArc a ∧
            (∀ z, S.chain.slimMap_ZSP35 (M.ψ.symm (a.F z)) =
              (S.chain.slimD₃_OCL hεr).arc k z.2) ∧
            (∀ b, range (fun z => a.F (z, iccEnd b)) = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              {(S.chain.slimD₃_OCL hεr).arc k (iccEnd b)})) ∧
            (∀ b : Bool, a.ends.kind b = none →
              ∃ (Ne : Set S.blockSpace_R74) (e : S.blockSpace_R74 → ℝ),
                IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
                (∀ y ∈ (a.ends.near b : Set W.Carrier),
                  S.chain.slimMap_ZSP35 (M.ψ.symm y) ∈ Ne) ∧
                ∀ y ∈ (a.ends.near b : Set W.Carrier),
                  a.ends.fn b y = e (S.chain.slimMap_ZSP35 (M.ψ.symm y))) ∧
            ∀ b : Bool, a.ends.kind b = none ↔
              (S.chain.slimD₃_OCL hεr).arc k (iccEnd b) ∉ S.chain.slimFacePoints_ZSP35))) ∧
      ∀ j : Fin (S.chain.slimD₃_OCL hεr).l, ∃ jx : Fin (Xc).count,
        (P.comp ((Xc).componentEquiv jx)).1 = range ((S.chain.slimD₃_OCL hεr).loop j) ∧
        ((∃ l : SphereLoopExit74 W, (Xc).exit jx = .sphereLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t) ∨
          (∃ l : TorusLoopExit74 W, (Xc).exit jx = .torusLoop l ∧
            l.region.O = M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹'
              range ((S.chain.slimD₃_OCL hεr).loop j)) ∧
            ∀ y ∈ l.region.O, ∀ t : ℝ, l.p y = Circle.exp (2 * Real.pi * t) ↔
              S.chain.slimMap_ZSP35 (M.ψ.symm y) = (S.chain.slimD₃_OCL hεr).loop j t)) :=
  by
    unfold slimExitOf3_OCL
    exact Classical.choose_spec (S.exists_slimExit_rel3_OCL B hT hεr zero P hK)

end At

section AtZ

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)

abbrev slimExitAt3_OCL :
    SlimExit74 (S.stagesAtZ_OCL B hT hεr A).A (S.stagesAtZ_OCL B hT hεr A).cut :=
  S.slimExitOf3_OCL B hT hεr (S.zsp02SmoothExit74 hεr) (S.stagesAtZ_OCL B hT hεr A) hK

end AtZ

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
