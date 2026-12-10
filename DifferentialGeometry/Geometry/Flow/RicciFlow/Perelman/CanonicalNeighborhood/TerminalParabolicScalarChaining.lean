module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicScalarComparison
public import DifferentialGeometry.Analysis.Sequences.Basic
public import DifferentialGeometry.Geometry.Metric.BallChain
public import DifferentialGeometry.Analysis.ODE.RiccatiChaining
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal

universe u


end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

section Promotion

theorem exists_scalar_le_mul_pow_of_modelCurvatureBound_chain {kappa : Real}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar D : Real, 0 < epsStar ∧ 1 < D ∧
      ∀ eps : Real, 0 < eps → eps ≤ epsStar → ∀ sigma : Real, 0 < sigma →
        ∀ Phi : Real → Real, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
            ∀ t ∈ Set.Icc (-(X.depth i)) 0, ∀ x : (X.term i).M,
              2 ≤ (X.term i).S.scalar t x → ∀ p : ℕ → (X.term i).M, p 0 = x →
                (∀ k : ℕ, 2 ≤ (X.term i).S.scalar t (p k)) →
                  (∀ k : ℕ, riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t)
                      (p k) (p (k + 1)) ≤
                    ENNReal.ofReal (1 / Real.sqrt (D ^ k * (X.term i).S.scalar t x))) →
                  ∀ n : ℕ, (X.term i).S.scalar t (p n) ≤ D ^ n * (X.term i).S.scalar t x := by
  obtain ⟨e, D₀, he, hD₀, hcmp_bound⟩ :=
    exists_scalar_le_mul_scalar_of_modelCurvatureBound (kappa := kappa) hmod
  refine ⟨e, max D₀ 2, he, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X i t ht x hx p hp0 hbig hchain n
  have hD₀le : D₀ ≤ max D₀ 2 := le_max_left _ _
  have hD1 : (1 : Real) < max D₀ 2 :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hcmp : ∀ y z : (X.term i).M, 2 ≤ (X.term i).S.scalar t y →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y z ≤
        ENNReal.ofReal (1 / Real.sqrt ((X.term i).S.scalar t y)) →
      (X.term i).S.scalar t z ≤ (max D₀ 2) * (X.term i).S.scalar t y := by
    intro y z hy hyz
    exact le_trans
      (hcmp_bound eps heps hle sigma hsigma Phi hPhi X i t ht y hy z hyz)
      (mul_le_mul_of_nonneg_right hD₀le (le_trans (by norm_num) hy))
  exact scalar_le_mul_pow_of_chain
    (d := fun y z : (X.term i).M =>
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y z)
    (R := fun y : (X.term i).M => (X.term i).S.scalar t y)
    (D := max D₀ 2) hD1 hcmp hp0 hbig hchain n

theorem riemannianEDistOf_lt_geomSeries_of_modelCurvatureBound_chain {kappa : Real}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar D : Real, 0 < epsStar ∧ 1 < D ∧
      ∀ eps : Real, 0 < eps → eps ≤ epsStar → ∀ sigma : Real, 0 < sigma →
        ∀ Phi : Real → Real, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
            ∀ t ∈ Set.Icc (-(X.depth i)) 0, ∀ x : (X.term i).M,
              2 ≤ (X.term i).S.scalar t x → ∀ p : ℕ → (X.term i).M, p 0 = x →
                  (∀ k : ℕ, riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t)
                      (p k) (p (k + 1)) ≤
                    ENNReal.ofReal (1 / Real.sqrt (D ^ k * (X.term i).S.scalar t x))) →
                  ∀ n : ℕ, riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) x (p n) <
                    ENNReal.ofReal (1 / Real.sqrt ((X.term i).S.scalar t x) *
                      (1 - 1 / Real.sqrt D)⁻¹) := by
  obtain ⟨e, D₀, he, hD₀, _hcmp⟩ :=
    exists_scalar_le_mul_scalar_of_modelCurvatureBound (kappa := kappa) hmod
  refine ⟨e, max D₀ 2, he, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X i t ht x hx p hp0 hchain n
  have hQpos : 0 < (X.term i).S.scalar t x := lt_of_lt_of_le (by norm_num) hx
  have hD1 : (1 : Real) < max D₀ 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hmain := DifferentialGeometry.Geometry.Metric.BallChain.riemannianEDistOf_lt_geomSeries_of_chain (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric t) (p := p) (Q := (X.term i).S.scalar t x)
    (D := max D₀ 2) hD1 hQpos hchain n
  rwa [hp0] at hmain

theorem scalar_le_mul_on_parabolicBall_of_modelCurvatureBound {kappa : Real}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar D : Real, 0 < epsStar ∧ 0 < D ∧
      ∀ eps : Real, 0 < eps → eps ≤ epsStar → ∀ sigma : Real, 0 < sigma →
        ∀ Phi : Real → Real, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
            ∀ t ∈ Set.Icc (-(X.depth i)) 0, ∀ z : (X.term i).M, ∀ A : Real,
              2 ≤ (X.term i).S.scalar t z → (X.term i).S.scalar t z ≤ A →
                ∀ y : (X.term i).M,
                  riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) z y ≤
                    ENNReal.ofReal (1 / Real.sqrt A) →
                  (X.term i).S.scalar t y ≤ D * A := by
  obtain ⟨e, D, he, hD, hcmp⟩ :=
    exists_scalar_le_mul_scalar_of_modelCurvatureBound (kappa := kappa) hmod
  refine ⟨e, D, he, hD, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X i t ht z A hz hzA y hy
  have hzpos : 0 < (X.term i).S.scalar t z := lt_of_lt_of_le (by norm_num) hz
  have hrad : 1 / Real.sqrt A ≤ 1 / Real.sqrt ((X.term i).S.scalar t z) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hzpos) (Real.sqrt_le_sqrt hzA)
  refine le_trans (hcmp eps heps hle sigma hsigma Phi hPhi X i t ht z hz y
    (le_trans hy (ENNReal.ofReal_le_ofReal hrad))) ?_
  exact mul_le_mul_of_nonneg_left hzA hD.le

end Promotion

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
