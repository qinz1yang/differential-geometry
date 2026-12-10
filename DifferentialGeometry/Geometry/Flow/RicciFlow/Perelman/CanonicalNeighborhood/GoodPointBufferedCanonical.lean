module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointArmBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedSourceRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical

public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem good_point_buffered_canonical {kappa alpha theta : ℝ}
    (ha : 0 < alpha) (haSmall : alpha < 1 / 44) (htheta : 0 < theta) :
    ∃ Lmin Lmax : ℝ, 0 < Lmin ∧ Lmin < Lmax ∧ ∀ H : ℝ, 0 < H →
      ∃ epsStar C : ℝ, 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
          (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
          (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
          IsSolutionOn S D →
          Set.Ioo (t - (epsStar * S.scalar t x)⁻¹) t ⊆ D.regular →
          OrientedWitness S D o epsStar kappa x t →
          Nonempty (BufferedCanonical S D alpha C H x t) ∧
          ∀ a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x, ∀ s v : ℝ,
            s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
            Real.sqrt (S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
            Real.sqrt (S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
            theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
              DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
            ∃ (neck : StrongNeck S D (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Set.Icc s a.length,
                a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Set.Icc v b.length,
                b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) y z ≤ C / Real.sqrt (S.scalar t x)) := by
  obtain ⟨Lmin, Lmax, epsArm, CArm, hLmin, hLmax, hepsArm, hepsAlpha, hCArm, harm⟩ :=
    exists_good_point_neck_arm_bounds kappa ha haSmall htheta
  refine ⟨Lmin, Lmax, hLmin, hLmax, ?_⟩
  intro H _hH
  obtain ⟨CBuffer, delta, hCBuffer, hdelta, _hdelta1, hbuffer⟩ :=
    exists_uniform_windowed_bufferedCanonical.{u} ha (by linarith) H
  let epsStar := min epsArm delta
  let C := max CArm CBuffer + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith [le_max_left CArm CBuffer]
  refine ⟨epsStar, C, lt_min hepsArm hdelta,
    (min_le_left _ _).trans_lt hepsAlpha, hC, ?_⟩
  intro M _ _ _ _ _ D S o x t hS hreg hw
  obtain ⟨B⟩ := hbuffer kappa M D S hS epsStar o x t (min_le_right _ _) hreg hw
  let P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D := { M := M, basepoint := x, S := S, isSolution := hS }
  have harm' := harm D P o epsStar x t hw.choose (min_le_left _ _) hreg
  refine ⟨⟨B.enlargeConstants (by dsimp only [C]; linarith [le_max_right CArm CBuffer])⟩, ?_⟩
  intro a b s v hs hv hsa hvb hang
  obtain ⟨neck, path, hinter, hano, hbno, hdiam⟩ := harm' a b s v hs hv hsa hvb hang
  refine ⟨neck, path, hinter, hano, hbno, ?_⟩
  intro y hy z hz
  exact (hdiam y hy z hz).trans (div_le_div_of_nonneg_right
    (by dsimp only [C]; linarith [le_max_left CArm CBuffer]) (Real.sqrt_nonneg _))

theorem exists_good_point_buffered_bounds_for_normalized_sequences
    {kappa alpha theta : ℝ} (ha : 0 < alpha)
    (haSmall : alpha < 1 / 44) (htheta : 0 < theta) :
    ∃ Lmin Lmax : ℝ, 0 < Lmin ∧ Lmin < Lmax ∧ ∀ H : ℝ, 0 < H →
      ∃ epsStar C : ℝ, 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
        ∀ {sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} epsStar kappa sigma Phi)
          (i : ℕ) (t : ℝ), t ∈ Icc (-X.depth i) 0 → ∀ x : (X.term i).M,
          2 ≤ (X.term i).S.scalar t x →
          Nonempty (BufferedCanonical (X.term i).S (X.interval i) alpha C H x t) ∧
          ∀ a b : Topology.ThreeManifold.MinimizingArm ((X.term i).S.metric t) x, ∀ s v : ℝ,
            s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
            Real.sqrt ((X.term i).S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
            Real.sqrt ((X.term i).S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
            theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
              DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
            ∃ (neck : StrongNeck (X.term i).S (X.interval i) (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Set.Icc s a.length,
                a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Set.Icc v b.length,
                b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric t) y z ≤ C / Real.sqrt ((X.term i).S.scalar t x)) := by
  obtain ⟨Lmin, Lmax, hLmin, hLmax, hmain⟩ :=
    good_point_buffered_canonical ha haSmall htheta
  refine ⟨Lmin, Lmax, hLmin, hLmax, ?_⟩
  intro H hH
  obtain ⟨epsStar, C, heps, hepsAlpha, hC, hbody⟩ := hmain H hH
  refine ⟨epsStar, C, heps, hepsAlpha, hC, ?_⟩
  intro sigma Phi X i t ht x hx
  have hw := X.higher_good i t ht x hx
  exact hbody (X.term i).M (X.interval i) (X.term i).S (X.orientation i) x t
    (X.term i).isSolution (X.regular_window_of_higher_good i ht hx hw.choose) hw

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
