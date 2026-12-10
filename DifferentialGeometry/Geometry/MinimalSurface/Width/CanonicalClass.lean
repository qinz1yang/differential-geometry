module

public import DifferentialGeometry.Geometry.MinimalSurface.Width.Comparison
public import DifferentialGeometry.Topology.LoopSpace.FreeLoopClass

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

universe u uK

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Width

open DifferentialGeometry.Topology.Manifold.Background

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]

def canonicalWidth (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) : ℝ :=
  classWidth g (Topology.positiveFreeContractibleClass o)

theorem canonicalWidth_nonneg (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) : 0 ≤ canonicalWidth g o :=
  classWidth_nonneg g (Topology.positiveFreeContractibleClass o)

theorem canonical_regularRepresentative_nonempty (o : TangentOrientationSection M) :
    Nonempty (DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := ThreeModel) (Topology.positiveFreeContractibleClass o)) :=
  DifferentialGeometry.Topology.LoopSpace.regularRepresentative_nonempty (I := ThreeModel) (Topology.positiveFreeContractibleClass o)

theorem canonicalWidth_smooth_near_minimizer (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) {n : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := ThreeModel) (Q := M) n) {η : ℝ} (hη : 0 < η) :
    ∃ Γ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := ThreeModel) (Topology.positiveFreeContractibleClass o),
      familyMaximum g Γ.1 < canonicalWidth g o + η ∧
        DifferentialGeometry.Topology.LoopSpace.HasContinuousSmoothLoopJets e Γ.1 :=
  rfs_width_finiteness g (Topology.positiveFreeContractibleClass o) e hη

theorem canonical_regularRepresentative_not_null
    (o : TangentOrientationSection M)
    (Γ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := ThreeModel) (Topology.positiveFreeContractibleClass o)) (q : M) :
    ¬ ContinuousMap.Homotopic (DifferentialGeometry.Topology.LoopSpace.contractibleRegularLoopInclusion.comp Γ.1)
      (ContinuousMap.const (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
        (⟨DifferentialGeometry.Topology.Homotopy.LoopModel.constantLoops q, DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q⟩ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContractibleContinuousLoop M)) := by
  intro h
  apply Topology.positiveFreeContractibleClass_nontrivial o q
  exact Γ.2.symm.trans ((DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.mk_eq_mk_iff _ _).mpr h)

theorem rfs_canonical_short_loop_fillings (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) :
    ∃ σ K₀ : ℝ, 0 < σ ∧ 0 ≤ K₀ ∧
      (∀ (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M), DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop g γ → DifferentialGeometry.Topology.LoopSpace.loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K₀ * DifferentialGeometry.Topology.LoopSpace.loopLength g γ ^ 2) ∧
      (∀ (K : Type uK) [TopologicalSpace K] [CompactSpace K]
        (Γ : DifferentialGeometry.Topology.LoopSpace.RegularFamily (I := ThreeModel) (Q := M) K),
        (∀ k, DifferentialGeometry.Topology.LoopSpace.loopLength g (Γ k).1.toContinuousLoop < σ) →
        ∃ F : C(Icc (0 : ℝ) 1 × K,
            DifferentialGeometry.Topology.LoopSpace.ContractibleRegularLoop (I := ThreeModel) (Q := M)),
          (∀ k, F (⟨0, by simp⟩, k) = Γ k) ∧
          ∀ k, F (⟨1, by simp⟩, k) = DifferentialGeometry.Topology.LoopSpace.constantContractibleRegularLoop ((Γ k).1 0)) ∧
      (∀ Γ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := ThreeModel) (Topology.positiveFreeContractibleClass o),
        ∃ k : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, σ ≤ DifferentialGeometry.Topology.LoopSpace.loopLength g (Γ.1 k).1.toContinuousLoop) := by
  classical
  obtain ⟨σ, K₀, hσ, hK₀, hfill, hcontract, hnull⟩ := DifferentialGeometry.Geometry.Measure.Area.rfs_short_loop_fillings.{uK} g
  refine ⟨σ, K₀, hσ, hK₀, hfill, hcontract, ?_⟩
  intro Γ
  by_contra h
  have hshort : ∀ k, DifferentialGeometry.Topology.LoopSpace.loopLength g (Γ.1 k).1.toContinuousLoop < σ := by
    intro k
    exact lt_of_not_ge (fun hk => h ⟨k, hk⟩)
  obtain ⟨q, hq⟩ := hnull (fun q => (Topology.ThreeManifold.rfs_homotopy_groups q).1) Γ.1 hshort
  exact canonical_regularRepresentative_not_null o Γ q hq

theorem canonicalWidth_scale (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) {c : ℝ} (hc : 0 < c) :
    canonicalWidth (scaleMetric c hc g) o = c * canonicalWidth g o :=
  classWidth_scale g hc (Topology.positiveFreeContractibleClass o)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

theorem rfs_canonical_width_lipschitz
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) (hdegree : Topology.ThreeManifold.orientedDegree oM oN f = 1) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    canonicalWidth h oN ≤ (L : ℝ) ^ 2 * canonicalWidth g oM := by
  have hw := rfs_width_lipschitz g h f L hf (Topology.positiveFreeContractibleClass oM)
  rw [Topology.positiveFreeContractibleClass_natural oM oN f hdegree] at hw
  exact hw

end DifferentialGeometry.Geometry.MinimalSurface.Width
