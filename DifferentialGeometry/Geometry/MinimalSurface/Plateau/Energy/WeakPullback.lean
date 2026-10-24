import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Metrizable.Urysohn
import DifferentialGeometry.Analysis.Integration.Integral.ComplexDerivative
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import DifferentialGeometry.Geometry.Metric.Pullback.Continuity
import DifferentialGeometry.Geometry.Metric.Pullback.Retraction
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Composition
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzWitness
import DifferentialGeometry.Analysis.Sobolev.Euclidean.PullbackEnergy
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Locality

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_diskMapEnergyDensity_comp_eq_weak_pullback_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) {R : ℝ} {v : V → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 R))
    (hvc : ContDiffOn ℝ 1 v (Metric.ball 0 R)) (hvK : MapsTo v (Metric.ball 0 R) K) :
    IntegrableOn (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
        (Metric.ball (0 : ℂ) R) ∧
      (∫ z in Metric.ball (0 : ℂ) R,
        diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z) =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) R, pullbackMetricCoefficients g r (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) / 2 := by
  exact DifferentialGeometry.Analysis.integral_dirichletEnergy_comp_eq_weak_pullback_of_contDiffOn
    g hU hr hK hKU hv hvc hvK

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem sum_integral_pullback_gradient_eq_two_mul_riemannianDiskEnergy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (u : closedDisk → M) {L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (L : ℝ≥0∞) * edist x y) :
    (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm x)))
        (fderiv ℝ (fun y => Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm y)))
          x (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y => Φ (diskExtension u (Complex.orthonormalBasisOneI.repr.symm y)))
          x (EuclideanSpace.single j 1))) = 2 * riemannianDiskEnergy g u := by
  let eₗ : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let eC : ℂ → V := eₗ.symm
  let U : ℂ → M := diskExtension u
  let v : V → F := fun x => Φ (U (eₗ x))
  obtain ⟨C, hCpos, hC⟩ := exists_lipschitzWith_comp_and_ae_norm_fderiv_sq_le g hΦ
  have hUlip : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (L : ℝ≥0∞) * edist x y :=
    diskExtension_riemannian_lipschitz g hu
  have hcomp_lip : LipschitzWith (C * L) (Φ ∘ U) := (hC U L hUlip).1
  have hv_lip : LipschitzWith (C * L) v := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    calc
      dist (v x) (v y) = dist ((Φ ∘ U) (eₗ x)) ((Φ ∘ U) (eₗ y)) := rfl
      _ ≤ ((C * L : ℝ≥0) : ℝ) * dist (eₗ x) (eₗ y) :=
        hcomp_lip.dist_le_mul (eₗ x) (eₗ y)
      _ = ((C * L : ℝ≥0) : ℝ) * dist x y := by rw [eₗ.isometry.dist_eq]
  let D : ℝ := ‖v 0‖ + ((C * L : ℝ≥0) : ℝ)
  have hD : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), ‖v x‖ ≤ D := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hdist := hv_lip.dist_le_mul x 0
    have htri : dist (v x) 0 ≤ dist (v x) (v 0) + dist (v 0) 0 :=
      dist_triangle (v x) (v 0) 0
    have hzero : dist (v 0) 0 = ‖v 0‖ := by rw [dist_eq_norm, sub_zero]
    have hdx : dist x 0 = ‖x‖ := by rw [dist_eq_norm, sub_zero]
    have hx1 : ‖x‖ ≤ 1 := by
      have hx' : dist x 0 < 1 := hx
      rw [dist_zero_right] at hx'
      exact hx'.le
    calc
      ‖v x‖ = dist (v x) 0 := by rw [dist_eq_norm, sub_zero]
      _ ≤ dist (v x) (v 0) + dist (v 0) 0 := htri
      _ ≤ ((C * L : ℝ≥0) : ℝ) * dist x 0 + ‖v 0‖ := by
        rw [hzero]
        gcongr
      _ = ((C * L : ℝ≥0) : ℝ) * ‖x‖ + ‖v 0‖ := by rw [hdx]
      _ ≤ ((C * L : ℝ≥0) : ℝ) * 1 + ‖v 0‖ := by
        gcongr
      _ = D := by dsimp only [D]; ring
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : V) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hfm : MemLp v 2 (volume.restrict (Metric.ball (0 : V) 1)) :=
    MemLp.of_bound hv_lip.continuous.aestronglyMeasurable D hD
  have hdfm : MemLp (fderiv ℝ v) 2 (volume.restrict (Metric.ball (0 : V) 1)) :=
    MemLp.of_bound (measurable_fderiv ℝ v).aestronglyMeasurable
      ((C * L : ℝ≥0) : ℝ)
      (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hv_lip)
  obtain ⟨hv, hrep, _⟩ :=
    exists_coordinate_memW1pWitness_fderiv_of_lipschitz hv_lip hfm hdfm
  have hvdiff : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), DifferentiableAt ℝ v x :=
    ae_restrict_of_ae hv_lip.ae_differentiableAt
  have hgrad : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), ∀ j,
      WithLp.toLp 2 (fun i => (hv i).weakGrad x j) =
        fderiv ℝ v x (EuclideanSpace.single j 1) := by
    filter_upwards [hvdiff] with x hx
    intro j
    ext i
    let Li : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    rw [hrep i x j]
    change fderiv ℝ (fun y => v y i) x (EuclideanSpace.single j 1) =
      (fderiv ℝ v x (EuclideanSpace.single j 1)) i
    rw [show (fun y => v y i) = Li ∘ v from rfl]
    rw [fderiv_comp x Li.differentiableAt hx, Li.fderiv]
    rfl
  have hmain := DifferentialGeometry.Analysis.integral_dirichletEnergy_comp_eq_weak_pullback
    (g := g) (r := r) (U := N) (K := Set.range Φ) hN hr
    (isCompact_range hΦ.continuous) hΦN (R := 1) hv hv_lip.continuous.continuousOn hvdiff hgrad
    (fun x _ => mem_range_self _)
  have hleft_apply (z : ℂ) : r (v (eC z)) = U z := by
    have hee : eₗ (eC z) = z := eₗ.apply_symm_apply z
    change r (Φ (U (eₗ (eC z)))) = U z
    rw [hee]
    exact hleft (U z)
  have hdens : (fun z : ℂ => diskMapEnergyDensity g (fun w => r (v (eC w))) z) =
      fun z => diskMapEnergyDensity g U z := by
    have hfun : (fun w : ℂ => r (v (eC w))) = U := funext hleft_apply
    rw [hfun]
  have henergy : riemannianDiskEnergy g u = ∫ z in Metric.ball (0 : ℂ) 1,
      diskMapEnergyDensity g U z := by
    rw [riemannianDiskEnergy_eq_integral_of_eqOn_openDisk (g := g)
      (u := u) (U := U) (fun z _ => rfl)]
    rw [restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)]
  change (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (Φ (U (eₗ x)))
        (fderiv ℝ v x (EuclideanSpace.single j 1))
        (fderiv ℝ v x (EuclideanSpace.single j 1))) = 2 * riemannianDiskEnergy g u
  have hsum : (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (v x)
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (v x)
          (fderiv ℝ v x (EuclideanSpace.single j 1))
          (fderiv ℝ v x (EuclideanSpace.single j 1)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx j]
  have hmain' : (∫ z in Metric.ball (0 : ℂ) 1,
      diskMapEnergyDensity g (fun w => r (v (eC w))) z) =
      (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) / 2 := hmain.2
  rw [hdens, ← henergy] at hmain'
  rw [hsum] at hmain'
  nlinarith

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

omit [CompactSpace M] in
theorem integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {N K : Set F}
    (hN : IsOpen N) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    (q : C(closedDisk, M)) (w : V → F)
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) K)
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z))) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g q =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) / 2 := by
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  have hmain := integral_diskMapEnergyDensity_comp_eq_weak_pullback_energy
    g hN hr hK hKN hv hvc hvK
  have henergy : (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
      pullbackMetricCoefficients g r (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in Metric.ball (0 : V) 1,
        pullbackMetricCoefficients g r (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hvw] with x hx
    rw [hx]
    rfl
  rw [henergy] at hmain
  have hμ := restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)
  have hclosed : IntegrableOn
      (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
      (Metric.closedBall (0 : ℂ) 1) := by
    simpa only [IntegrableOn, ← hμ] using hmain.1
  have heq : diskMapEnergyDensity g (diskExtension q) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
    filter_upwards [ae_disk_interior] with z hz
    have hgerm : diskExtension q =ᶠ[𝓝 z]
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact hq y hy
    unfold diskMapEnergyDensity diskMapPartial
    rw [hgerm.mfderiv_eq, hgerm.self_of_nhds]
    have hcast :
        (tangentSpaceCast 𝓘(ℝ, E)
            (r (v (Complex.orthonormalBasisOneI.repr z)))
            (r (v (Complex.orthonormalBasisOneI.repr z))) :
          TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z))) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z)))) =
        ContinuousLinearMap.id ℝ _ := by
      ext w
      rfl
    rw [hcast]
    simp
  refine ⟨hclosed.congr heq.symm, ?_⟩
  change (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension q) z) = _
  rw [integral_congr_ae heq, ← hμ]
  exact hmain.2

end DifferentialGeometry.Geometry

end
