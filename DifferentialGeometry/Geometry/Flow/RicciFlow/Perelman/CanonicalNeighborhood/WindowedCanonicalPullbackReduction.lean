module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientCanonicalNeighborhood
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalClassificationNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientModelClassification

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem kappaUniformCanonicalClassification_of_buffered_canonical_pullback
    (hpb : ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t →
              Nonempty (CanonicalWitness S D eps C1 C2 x t)) :
    kappaUniformCanonicalClassification.{u} := by
  intro eps heps heps44
  obtain ⟨epsCan, hepsCan, hmain⟩ := hpb
  obtain ⟨C1, C2, hC1, hC2, hfinal⟩ :=
    hmain (min (eps / 2) epsCan) (lt_min (by linarith) hepsCan) (min_le_right _ _)
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  obtain ⟨delta, hdelta, hdelta1, hmain'⟩ := hfinal kappa hkappa
  refine ⟨delta, hdelta, hdelta1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
  obtain ⟨W⟩ := hmain' M D S hS o x t hreg hw
  exact ⟨W.monoEps (min_le_left _ _) (by linarith)⟩

theorem buffered_canonical_pullback_iff_kappaUniformCanonicalClassification :
    kappaUniformCanonicalClassification.{u} ↔
      (∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
        ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
          ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
            ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
              [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
              (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
              IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
              Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
              OrientedWitness S D o delta kappa x t →
                Nonempty (CanonicalWitness S D eps C1 C2 x t)) :=
  ⟨fun hclass => buffered_canonical_pullback_of_classification hclass,
    fun hpb => kappaUniformCanonicalClassification_of_buffered_canonical_pullback hpb⟩

theorem kappaUniformCanonicalClassification_iff_witness_tolerance :
    kappaUniformCanonicalClassification.{u} ↔
      (∀ eps : ℝ, 0 < eps → eps < 1 / 11 →
        ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
          ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
            ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
              [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
              (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
              IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
              Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
              OrientedWitness S D o delta kappa x t →
                Nonempty (CanonicalWitness S D eps C1 C2 x t)) := by
  constructor
  · intro hclass eps heps heps11
    obtain ⟨C1, C2, hC1, hC2, hfinal⟩ :=
      hclass (min eps (1 / 44)) (lt_min heps (by norm_num)) (min_le_right _ _)
    refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
    obtain ⟨delta, hdelta, hdelta1, hmain⟩ := hfinal kappa hkappa
    refine ⟨delta, hdelta, hdelta1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
    obtain ⟨W⟩ := hmain M D S hS o x t hreg hw
    have hmin : min eps (1 / 44) ≤ eps := min_le_left _ _
    exact ⟨W.monoEps (by linarith) heps11⟩
  · intro hclass eps heps heps44
    obtain ⟨C1, C2, hC1, hC2, hfinal⟩ := hclass (eps / 2) (by linarith) (by linarith)
    exact ⟨C1, C2, hC1, hC2, fun kappa hkappa => hfinal kappa hkappa⟩

theorem kappaUniformCanonicalClassification_iff_tolerance_half :
    kappaUniformCanonicalClassification.{u} ↔
      (∀ eps : ℝ, 0 < eps → eps < 1 / 11 →
        ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
          ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
            ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
              [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
              (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
              IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
              Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
              OrientedWitness S D o delta kappa x t →
                Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) := by
  constructor
  · intro hclass eps heps heps11
    obtain ⟨C1, C2, hC1, hC2, hfinal⟩ :=
      hclass (min eps (1 / 44)) (lt_min heps (by norm_num)) (min_le_right _ _)
    refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
    obtain ⟨delta, hdelta, hdelta1, hmain⟩ := hfinal kappa hkappa
    refine ⟨delta, hdelta, hdelta1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
    obtain ⟨W⟩ := hmain M D S hS o x t hreg hw
    have hmin : min eps (1 / 44) ≤ eps := min_le_left _ _
    exact ⟨W.monoEps (by linarith) (by linarith)⟩
  · intro hclass eps heps heps44
    exact hclass eps heps (by linarith)

theorem buffered_canonical_pullback_of_ancientModelClassification
    (hgap : ∀ (kappa : ℝ), 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P →
          IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant P)
    (hclass : ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
        ∀ P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
          (IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant P) →
          PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
            Nonempty (CanonicalWitness P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (eps / 2) C1 C2 P.basepoint 0))
    (htransfer : ∀ (eps C1 C2 kappa delta : ℝ)
      (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
      IsSolutionOn S D → ∀ (x : M) (t : ℝ),
      Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular → ∀ (W : WindowedModelWitness delta kappa S D x t),
      Nonempty (CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (eps / 2) C1 C2 W.model.basepoint 0) →
        Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t →
              Nonempty (CanonicalWitness S D eps C1 C2 x t) :=
  buffered_canonical_pullback_of_classification
    (kappaUniformCanonicalClassification_of_ancientModelClassification hgap hclass htransfer)

theorem kappaUniformCanonicalClassification_iff_single_constant :
    kappaUniformCanonicalClassification.{u} ↔
      (∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ kappa : ℝ, 0 < kappa →
          ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
            ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
              [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
              (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
              IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
              Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
              OrientedWitness S D o delta kappa x t →
                Nonempty (CanonicalWitness S D (eps / 2) C C x t)) := by
  constructor
  · intro hclass eps heps heps44
    obtain ⟨C1, C2, hC1, hC2, hfinal⟩ := hclass eps heps heps44
    refine ⟨max C1 C2, hC1.trans (le_max_left C1 C2), fun kappa hkappa => ?_⟩
    obtain ⟨delta, hdelta, hdelta1, hmain⟩ := hfinal kappa hkappa
    refine ⟨delta, hdelta, hdelta1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
    obtain ⟨W⟩ := hmain M D S hS o x t hreg hw
    exact ⟨W.enlargeConstants (le_max_left C1 C2) (le_max_right C1 C2)⟩
  · intro hclass eps heps heps44
    obtain ⟨C, hC, hfinal⟩ := hclass eps heps heps44
    exact ⟨C, C, hC, hC, fun kappa hkappa => hfinal kappa hkappa⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

def WindowedCanonicalPullbackAt (eps : ℝ) : Prop :=
  ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ (x : M) (t : ℝ),
        Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        WindowedModelWitness delta kappa S D x t → Nonempty (CanonicalWitness S D eps C1 C2 x t)

def OrientedCanonicalPullbackAt (eps : ℝ) : Prop :=
  ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
        Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        OrientedWitness S D o delta kappa x t → Nonempty (CanonicalWitness S D eps C1 C2 x t)

omit [T2Space M] [SigmaCompactSpace M] in
def WindowedModelWitness.monoKappa {eps kappa kappa' : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa' S D x t) (hpos : 0 < kappa) (hle : kappa ≤ kappa') :
    WindowedModelWitness eps kappa S D x t :=
  { W with model_ancient := isAncientKappaSolution_of_kappa_le W.model_ancient hpos hle }

omit [T2Space M] [SigmaCompactSpace M] in
theorem OrientedWitness.mono_kappa {eps kappa kappa' : ℝ} {x : M} {t : ℝ}
    {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} (W : OrientedWitness S D o eps kappa' x t)
    (hpos : 0 < kappa) (hle : kappa ≤ kappa') :
    OrientedWitness S D o eps kappa x t := by
  obtain ⟨W', oN, hO⟩ := W
  exact ⟨W'.monoKappa hpos hle, oN, hO⟩

theorem windowedCanonicalPullbackAt_mono {eps eps' : ℝ}
    (h : WindowedCanonicalPullbackAt.{u} eps) (hle : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    WindowedCanonicalPullbackAt.{u} eps' := by
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := h
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  obtain ⟨delta, hd, hd1, himp⟩ := hmain kappa hkappa
  refine ⟨delta, hd, hd1, fun M _ _ _ _ _ D S hS x t hreg hw => ?_⟩
  obtain ⟨W⟩ := himp M D S hS x t hreg hw
  exact ⟨W.monoEps hle hsmall⟩

theorem orientedCanonicalPullbackAt_mono {eps eps' : ℝ}
    (h : OrientedCanonicalPullbackAt.{u} eps) (hle : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    OrientedCanonicalPullbackAt.{u} eps' := by
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := h
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  obtain ⟨delta, hd, hd1, himp⟩ := hmain kappa hkappa
  refine ⟨delta, hd, hd1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
  obtain ⟨W⟩ := himp M D S hS o x t hreg hw
  exact ⟨W.monoEps hle hsmall⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem orientedCanonicalPullbackAt_of_windowedCanonicalPullbackAt {eps : ℝ}
    (h : WindowedCanonicalPullbackAt.{u} eps) : OrientedCanonicalPullbackAt.{u} eps := by
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := h
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  obtain ⟨delta, hd, hd1, himp⟩ := hmain kappa hkappa
  refine ⟨delta, hd, hd1, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
  obtain ⟨W, _, _⟩ := hw
  exact himp M D S hS x t hreg W

omit [T2Space M] [SigmaCompactSpace M] in
theorem windowedCanonicalPullbackAt_iff_kappa_le_one {eps : ℝ} :
    WindowedCanonicalPullbackAt.{u} eps ↔
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa → kappa ≤ 1 →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            WindowedModelWitness delta kappa S D x t →
              Nonempty (CanonicalWitness S D eps C1 C2 x t) := by
  constructor
  · intro h
    obtain ⟨C1, C2, hC1, hC2, hmain⟩ := h
    exact ⟨C1, C2, hC1, hC2, fun kappa hkappa _ => hmain kappa hkappa⟩
  · rintro ⟨C1, C2, hC1, hC2, hmain⟩
    refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
    by_cases hkappa1 : kappa ≤ 1
    · exact hmain kappa hkappa hkappa1
    · obtain ⟨delta, hd, hd1, himp⟩ := hmain 1 one_pos le_rfl
      exact ⟨delta, hd, hd1, fun M _ _ _ _ _ D S hS x t hreg hw =>
        himp M D S hS x t hreg (hw.monoKappa one_pos (not_le.mp hkappa1).le)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem orientedCanonicalPullbackAt_iff_kappa_le_one {eps : ℝ} :
    OrientedCanonicalPullbackAt.{u} eps ↔
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa → kappa ≤ 1 →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t →
              Nonempty (CanonicalWitness S D eps C1 C2 x t) := by
  constructor
  · intro h
    obtain ⟨C1, C2, hC1, hC2, hmain⟩ := h
    exact ⟨C1, C2, hC1, hC2, fun kappa hkappa _ => hmain kappa hkappa⟩
  · rintro ⟨C1, C2, hC1, hC2, hmain⟩
    refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
    by_cases hkappa1 : kappa ≤ 1
    · exact hmain kappa hkappa hkappa1
    · obtain ⟨delta, hd, hd1, himp⟩ := hmain 1 one_pos le_rfl
      exact ⟨delta, hd, hd1, fun M _ _ _ _ _ D S hS o x t hreg hw =>
        himp M D S hS o x t hreg (hw.mono_kappa one_pos (not_le.mp hkappa1).le)⟩

theorem windowedCanonicalPullback_iff_forall_eps_le :
    windowedCanonicalPullback.{u} ↔
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 → WindowedCanonicalPullbackAt.{u} eps := by
  constructor
  · intro h eps heps heps44
    obtain ⟨epsCan, hepsCan, hmain⟩ := h
    exact windowedCanonicalPullbackAt_mono
      (hmain (min eps epsCan) (lt_min heps hepsCan) (min_le_right _ _))
      (min_le_left _ _) (by linarith)
  · intro h
    exact ⟨1 / 44, by norm_num, fun eps heps heps44 => h eps heps heps44⟩

theorem kappaUniformCanonicalClassification_iff_forall_eps_le :
    kappaUniformCanonicalClassification.{u} ↔
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 → OrientedCanonicalPullbackAt.{u} eps := by
  constructor
  · intro h eps heps heps44
    obtain ⟨epsCan, hepsCan, hmain⟩ := buffered_canonical_pullback_of_classification h
    exact orientedCanonicalPullbackAt_mono
      (hmain (min eps epsCan) (lt_min heps hepsCan) (min_le_right _ _))
      (min_le_left _ _) (by linarith)
  · intro h
    exact kappaUniformCanonicalClassification_of_buffered_canonical_pullback
      ⟨1 / 44, by norm_num, fun eps heps heps44 => h eps heps heps44⟩

theorem windowedCanonicalPullback_iff_forall_nat :
    windowedCanonicalPullback.{u} ↔
      ∀ n : ℕ, WindowedCanonicalPullbackAt.{u} (1 / (44 * ((n : ℝ) + 1))) := by
  constructor
  · intro h n
    have hpos : 0 < 1 / (44 * ((n : ℝ) + 1)) := by positivity
    have hle : 1 / (44 * ((n : ℝ) + 1)) ≤ 1 / 44 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    exact (windowedCanonicalPullback_iff_forall_eps_le.mp h) _ hpos hle
  · intro h
    rw [windowedCanonicalPullback_iff_forall_eps_le]
    intro eps heps heps44
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (44 * eps))
    have hpos44 : 0 < 44 * eps := by positivity
    have hN' : 1 < ((N : ℝ) + 1) * (44 * eps) := by
      have hlt : 1 < (N : ℝ) * (44 * eps) := (div_lt_iff₀ hpos44).mp hN
      nlinarith
    have hbase : 1 / (44 * ((N : ℝ) + 1)) ≤ eps := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hN']
    exact windowedCanonicalPullbackAt_mono (h N) hbase (by linarith)

theorem not_windowedCanonicalPullbackAt_of_one_le {kappa : ℝ}
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hanc : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P)
    (hbase : PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M) {eps : ℝ} (heps : 1 ≤ eps) :
    ¬ WindowedCanonicalPullbackAt.{u} eps := by
  intro h
  obtain ⟨C1, C2, _hC1, _hC2, hmain⟩ := h
  obtain ⟨delta, hd, hd1, himp⟩ := hmain kappa hanc.kappa_pos
  obtain ⟨W, _, _⟩ := orientedWitness_self P hanc hbase o hd hd1
  obtain ⟨Wc⟩ := himp P.M DifferentialGeometry.Geometry.Neck.ancientTimeInterval P.S P.isSolution P.basepoint 0 (fun _ hs => hs.2) W
  exact absurd Wc.eps_lt_one (not_lt.mpr heps)

theorem not_orientedCanonicalPullbackAt_of_one_le {kappa : ℝ}
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hanc : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P)
    (hbase : PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M) {eps : ℝ} (heps : 1 ≤ eps) :
    ¬ OrientedCanonicalPullbackAt.{u} eps := by
  intro h
  obtain ⟨C1, C2, _hC1, _hC2, hmain⟩ := h
  obtain ⟨delta, hd, hd1, himp⟩ := hmain kappa hanc.kappa_pos
  obtain ⟨Wc⟩ := himp P.M DifferentialGeometry.Geometry.Neck.ancientTimeInterval P.S P.isSolution o P.basepoint 0 (fun _ hs => hs.2)
    (orientedWitness_self P hanc hbase o hd hd1)
  exact absurd Wc.eps_lt_one (not_lt.mpr heps)

theorem kappa_canonical_neighborhood_of_windowedCanonicalPullback
    (h : windowedCanonicalPullback.{u}) :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∀ P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
          IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
          DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M →
            Nonempty (CanonicalWitness P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 P.basepoint 0) := by
  obtain ⟨epsCan, hepsCan, hmain⟩ := h
  refine ⟨epsCan, hepsCan, fun eps heps hepsCan' => ?_⟩
  obtain ⟨C1, C2, hC1, hC2, hmain'⟩ := hmain eps heps hepsCan'
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa P hanc hbase o => ?_⟩
  obtain ⟨delta, hd, hd1, himp⟩ := hmain' kappa hkappa
  obtain ⟨W, _, _⟩ := orientedWitness_self P hanc hbase o hd hd1
  exact himp P.M DifferentialGeometry.Geometry.Neck.ancientTimeInterval P.S P.isSolution P.basepoint 0 (fun _ hs => hs.2) W

theorem windowedCanonicalPullback_of_ancientModelClassification_halfWindow
    (hgap : ∀ (kappa : ℝ), 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P →
          IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant P)
    (hclass : ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
        ∀ P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
          (IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant P) →
          PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P 1 →
            Nonempty (CanonicalWitness P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (eps / 2) C1 C2 P.basepoint 0))
    (htransfer : ∀ (eps C1 C2 kappa : ℝ)
      (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
      IsSolutionOn S D → ∀ (x : M) (t : ℝ),
      Set.Ioo (t - ((1 / 2) * S.scalar t x)⁻¹) t ⊆ D.regular →
      ∀ (W : WindowedModelWitness (1 / 2) kappa S D x t),
      Nonempty (CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (eps / 2) C1 C2 W.model.basepoint 0) →
        Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) :
    windowedCanonicalPullback.{u} := by
  refine ⟨1 / 88, by norm_num, fun eps heps heps88 => ?_⟩
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := hclass (2 * eps) (by linarith) (by linarith)
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  refine ⟨1 / 2, by norm_num, by norm_num, fun M _ _ _ _ _ D S hS x t hreg hw => ?_⟩
  have htransfer' := htransfer (2 * eps) C1 C2 kappa M D S hS x t hreg hw
    (hmain hw.model (hgap kappa hkappa hw.model hw.model_ancient) hw.model_scalar_base)
  have hcancel : 2 * eps / 2 = eps := by ring
  rwa [hcancel] at htransfer'

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
