module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BallVolumeBound
public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

set_option autoImplicit false

noncomputable section

open Bundle Metric MeasureTheory Set
open scoped ContDiff Manifold
open scoped EuclideanSpace

namespace DifferentialGeometry
namespace Geometry

universe u uE uH

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [ConnectedSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_isometric_quotient_round_sphere_of_constant_positive_sectional_curvature
    {n : ℕ} [NeZero n] (hn : 1 < n)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (c : ℝ) (hc : 0 < c)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) x X Y Z =
        c • (g.inner x Y Z • X - g.inner x X Z • Y)) :
    ∃ data : RoundSphereQuotient.{0, u}
        (EuclideanSpace ℝ (Fin (n + 1))) n,
      Nonempty (M ≃ₘ⟮I, 𝓡 n⟯ data.Q) := by
  have hsec : ∀ (x : M) (X Y : TangentSpace I x),
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y) := by
    intro x X Y
    have hriem := eq_inner_riem (I := I) (M := M) g x X Y Y X
    rw [hriem, hR x X Y Y]
    simp only [map_sub, map_smul]
    ring
  have hdim2 : 2 ≤ Module.finrank ℝ E := by
    rw [hdim]
    omega
  have hsecLower : ∀ x : M, Comparison.SectionalBoundedBelowAt (I := I) g x c := by
    intro x v w
    rw [hsec x v w]
    exact le_of_eq (by ring)
  have hRic' : Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * c) :=
    Comparison.ricciLower_of_sectionalBoundedBelow (I := I) g (K := c) hsecLower
  have hcast : (((Module.finrank ℝ E - 1 : ℕ) : ℝ)) =
      ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E)]
    norm_num
  have hRic : Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (((Module.finrank ℝ E : ℝ) - 1) * c) := by
    rw [← hcast]
    exact hRic'
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact NeZero.ne n⟩
  let : CompactSpace M :=
    Comparison.BonnetMyers.bonnet_myers_compactSpace_of_ricci_bound
      (I := I) (M := M) g hdim2 hc hRic hEnorm
  obtain ⟨data, Φ⟩ :=
    roundSphereQuotientOfConstantPositiveSectionalCurvature
      (I := I) (M := M) hn inferInstance inferInstance hbdry hdim g c hc hsec
  exact ⟨data, ⟨Φ⟩⟩


section SphericalVolumeBound

variable {Z : Type u} [TopologicalSpace Z]
local instance sphericalMeasurable : MeasurableSpace Z := borel Z
local instance sphericalBorel : BorelSpace Z := ⟨rfl⟩

theorem ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_univ_of_constantCurvature
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z]
    [T2Space Z] [CompactSpace Z] [SimplyConnectedSpace Z]
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z)
    (hcc : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At h z (fun i : Fin 4 => ![v, w, w, v] i) =
        (1 / 6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w) ^ 2)) :
    ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z h univ := by
  have hsec : ∀ x : Z, ∀ X Y : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h x X Y Y X =
        (1 / 6 : ℝ) *
          (h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y) := by
    intro x X Y
    have hvec : vec4 X Y Y X = (fun i : Fin 4 => ![X, Y, Y, X] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply, hvec, hcc, sq]
  obtain ⟨Φ, hΦ⟩ :=
    exists_isometry_round_sphere_of_constant_positive_sectional_curvature
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) (n := 3) (by norm_num)
      (by simp) h (1 / 6) (by norm_num) hsec
  let F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
    { toPartialEquiv := Φ.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := Φ.contMDiff.contMDiffOn
      contMDiffOn_invFun := Φ.symm.contMDiff.contMDiffOn }
  have hcmp := DifferentialGeometry.Geometry.Neck.riemannianVolumeMeasure_image_sandwich
    (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (k := h)
    (g := roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
    F isOpen_univ (by simp [F]) isCompact_univ (subset_univ _)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 6)
    (fun y hy v => by
      dsimp only [F]
      have hG : (Φ.toHomeomorph.toPartialEquiv :
          Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          (Φ : Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := rfl
      rw [hG]
      have hh := hΦ y v v
      rw [hh]
      nlinarith)
    (fun y hy v => by
      dsimp only [F]
      have hG : (Φ.toHomeomorph.toPartialEquiv :
          Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          (Φ : Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := rfl
      rw [hG]
      rw [hΦ y v v])
  have himage : (F.toPartialEquiv : Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ''
      Set.univ = Set.univ := by
    change (Φ : Z → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) '' Set.univ = Set.univ
    exact image_univ_of_surjective Φ.surjective
  have hupper := hcmp.2
  rw [himage] at hupper
  rw [show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]] at hupper
  have hd : ENNReal.ofReal (Real.sqrt ((1 / 6 : ℝ) ^ 3)) *
      ENNReal.ofReal (6 * Real.sqrt 6) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hsq : Real.sqrt ((1 / 6 : ℝ) ^ 3) * (6 * Real.sqrt 6) = 1 := by
      rw [show (1 / 6 : ℝ) ^ 3 = 1 / 216 by norm_num]
      rw [show Real.sqrt (1 / 216 : ℝ) = 1 / (6 * Real.sqrt 6) by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / (6 * Real.sqrt 6) by positivity)]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num]
      field_simp
    rw [hsq, ENNReal.ofReal_one]
  have hmul : riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) Set.univ *
      ENNReal.ofReal (6 * Real.sqrt 6) ≤
      riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h Set.univ := by
    calc
      riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) Set.univ *
          ENNReal.ofReal (6 * Real.sqrt 6) ≤
          (ENNReal.ofReal (Real.sqrt ((1 / 6 : ℝ) ^ 3)) *
            riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (M := Z) h Set.univ) * ENNReal.ofReal (6 * Real.sqrt 6) := by
            gcongr
      _ = riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h Set.univ := by
            rw [mul_assoc, mul_comm _ (ENNReal.ofReal (6 * Real.sqrt 6)),
              ← mul_assoc, hd, one_mul]
  calc
    ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) =
        ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (6 * Real.sqrt 6) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ ≤ riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) Set.univ *
          ENNReal.ofReal (6 * Real.sqrt 6) := by
          gcongr
          exact ofReal_four_pi_div_three_le_riemannianVolumeMeasure_roundMetric_univ
    _ ≤ riemannianVolumeMeasure (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h Set.univ := hmul

end SphericalVolumeBound

end Geometry
end DifferentialGeometry
