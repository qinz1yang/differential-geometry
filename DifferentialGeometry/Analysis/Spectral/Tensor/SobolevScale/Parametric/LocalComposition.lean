module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Product
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.ScalarComposition
public import DifferentialGeometry.Analysis.Sobolev.Nemytskii.Composition

@[expose] public section

noncomputable section
open Manifold Set
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, ℝ) M] [T2Space M] [SigmaCompactSpace M]

local notation "I" => 𝓘(ℝ, ℝ)

omit [BoundarylessManifold I M] in
private theorem ccTensorToHs_scalar_sub
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) :
    Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S - T) = Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S - Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 T :=
  (ccToHsLin g 0 1).map_sub S T

omit [BoundarylessManifold 𝓘(ℝ, ℝ) M] in
private theorem scalar0_sub_norm_le_piLp
    (g : SmoothRiemannianMetric I M) (S T : ι → SmoothCcTensor g 0 0) (x : M) :
    ‖(fun i => TensorRSField.scalar0 (S i).toSection x) -
      (fun i => TensorRSField.scalar0 (T i).toSection x)‖ ≤
    ‖scalarHsToContinuous g‖ *
      ‖WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) -
        WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro i
  have hval := scalarHsToContinuous_apply_ccTensorToHs g (S i - T i) x
  have hbound := (ContinuousMap.norm_coe_le_norm
      (scalarHsToContinuous g (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0
        ((Module.finrank ℝ ℝ / 2 + 1 : ℕ) : ℝ) (S i - T i))) x).trans
    ((scalarHsToContinuous g).le_opNorm (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0
      ((Module.finrank ℝ ℝ / 2 + 1 : ℕ) : ℝ) (S i - T i)))
  rw [hval, SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub] at hbound
  have heq : ((Module.finrank ℝ ℝ / 2 + 1 : ℕ) : ℝ) = 1 := by norm_num
  have hnorm : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((Module.finrank ℝ ℝ / 2 + 1 : ℕ) : ℝ)
      (S i - T i)‖ = ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i - T i)‖ := by rw [heq]
  rw [hnorm, ccTensorToHs_scalar_sub] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
    (WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) -
      WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))) i) (norm_nonneg _))

theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball
    (g : SmoothRiemannianMetric I M) (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (c0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) (r : ℝ)
    (hRange : ∀ S : ι → SmoothCcTensor g 0 0,
      WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) ∈ Metric.ball c0 r →
      ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : ι → SmoothCcTensor g 0 0)
      (hS : WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) ∈ Metric.ball c0 r)
      (hT : WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)) ∈ Metric.ball c0 r),
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1
        (SmoothCcTensor.scalarCompOn S F hF (fun x => hKU (hRange S hS x)) -
          SmoothCcTensor.scalarCompOn T F hF (fun x => hKU (hRange T hT x)))‖ ≤
        C * ‖WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) -
          WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
    g F hF hU hK hKU
  let L := ‖scalarHsToContinuous g‖
  let R := max 0 (‖c0‖ + r)
  let n : ℝ := Fintype.card ι
  refine ⟨C * (n + L * (n * R)), mul_nonneg hC (by positivity), ?_⟩
  intro S T hS hT
  let eS := WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i))
  let eT := WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))
  let d := ‖eS - eT‖
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hL : 0 ≤ L := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hsum : (∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i - T i)‖) ≤ n * d := by
    calc
      _ ≤ ∑ _i : ι, d := by
        apply Finset.sum_le_sum
        intro i _
        rw [ccTensorToHs_scalar_sub]
        exact PiLp.norm_apply_le (eS - eT) i
      _ = _ := by simp [n]
  have hnormT : ‖eT‖ ≤ R :=
    (norm_lt_of_mem_ball hT).le.trans (le_max_right _ _)
  have hsumT : (∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)‖) ≤ n * R := by
    calc
      _ ≤ ∑ _i : ι, R := Finset.sum_le_sum
        (fun i _ => (PiLp.norm_apply_le eT i).trans hnormT)
      _ = _ := by simp [n]
  have hraw := hbound S T (hRange S hS) (hRange T hT) (L * d)
    (mul_nonneg hL hd) (fun x => scalar0_sub_norm_le_piLp g S T x)
  calc
    _ ≤ C * ((∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i - T i)‖) +
        (L * d) * ∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)‖) := hraw
    _ ≤ C * (n * d + (L * d) * (n * R)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hsum (mul_le_mul_of_nonneg_left hsumT (mul_nonneg hL hd))) hC
    _ = (C * (n + L * (n * R))) * d := by ring

end DifferentialGeometry.Analysis.Spectral
noncomputable section
open scoped NNReal ENNReal
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

local instance Tensor.SobolevScale.Parametric.hsNorm (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) :
    NormedAddCommGroup (TensorHs g 0 0 1) := TensorHs.instNormedAddCommGroup
private local instance Tensor.SobolevScale.Parametric.hsSpace (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) :
    NormedSpace ℝ (Tensor.SobolevScale.TensorHs g 0 0 1) :=
  (Tensor.SobolevScale.TensorHs.instInnerProductSpace (g := g) (r := 0) (s := 0) (σ := 1)).toNormedSpace
private local instance hsComplete (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) :
    CompleteSpace (Tensor.SobolevScale.TensorHs g 0 0 1) := Tensor.SobolevScale.TensorHs.instCompleteSpace

theorem exists_scalarH1Pi_ball_range_subset
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M)
    (u0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1))
    {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hu0 : range (scalarH1PiToContinuous g u0) ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : Set (ι → ℝ), IsCompact K ∧ K ⊆ U ∧
      ∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g u) ⊆ K := by
  obtain ⟨K, hK, hKU, hball⟩ :=
    (scalarH1PiToContinuous g).continuous.continuousAt.exists_isCompact_range_subset hU hu0
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hball
  exact ⟨r, hr, K, hK, hKU, fun u hu => hb hu⟩

private theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball_of_range
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (c0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : ι → SmoothCcTensor g 0 0)
      (_hS : WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) ∈ Metric.ball c0 r)
      (_hT : WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)) ∈ Metric.ball c0 r)
      (hSK : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K)
      (hTK : ∀ x, (fun i => TensorRSField.scalar0 (T i).toSection x) ∈ K),
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1
        (SmoothCcTensor.scalarCompOn S F hF (fun x => hKU (hSK x)) -
          SmoothCcTensor.scalarCompOn T F hF (fun x => hKU (hTK x)))‖ ≤
        C * ‖WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) -
          WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
    g F hF hU hK hKU
  let L := ‖scalarHsToContinuous g‖
  let R := max 0 (‖c0‖ + r)
  let n : ℝ := Fintype.card ι
  refine ⟨C * (n + L * (n * R)), mul_nonneg hC (by positivity), ?_⟩
  intro S T hS hT hSK hTK
  let eS := WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i))
  let eT := WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i))
  let d := ‖eS - eT‖
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hL : 0 ≤ L := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hsum : (∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i - T i)‖) ≤ n * d := by
    calc
      _ ≤ ∑ _i : ι, d := by
        apply Finset.sum_le_sum
        intro i _
        rw [ccTensorToHs_scalar_sub]
        exact PiLp.norm_apply_le (eS - eT) i
      _ = _ := by simp [n]
  have hnormT : ‖eT‖ ≤ R :=
    (norm_lt_of_mem_ball hT).le.trans (le_max_right _ _)
  have hsumT : (∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)‖) ≤ n * R := by
    calc
      _ ≤ ∑ _i : ι, R := Finset.sum_le_sum
        (fun i _ => (PiLp.norm_apply_le eT i).trans hnormT)
      _ = _ := by simp [n]
  have hraw := hbound S T hSK hTK (L * d)
    (mul_nonneg hL hd) (fun x => scalar0_sub_norm_le_piLp g S T x)
  calc
    _ ≤ C * ((∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i - T i)‖) +
        (L * d) * ∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (T i)‖) := hraw
    _ ≤ C * (n * d + (L * d) * (n * R)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hsum (mul_le_mul_of_nonneg_left hsumT (mul_nonneg hL hd))) hC
    _ = (C * (n + L * (n * R))) * d := by ring

theorem exists_scalarH1_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1))
    (hu0 : range (scalarH1PiToContinuous g u0) ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → Tensor.SobolevScale.TensorHs g 0 0 1,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g u) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (N u) x = F (scalarH1PiToContinuous g u x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i)), hS⟩ =
            Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  classical
  let e : (ι → SmoothCcTensor g 0 0) → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1) :=
    fun S => WithLp.toLp 2 (fun i => Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (S i))
  let comp (S : ι → SmoothCcTensor g 0 0) : Tensor.SobolevScale.TensorHs g 0 0 1 :=
    if h : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U then
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (SmoothCcTensor.scalarCompOn S F hF h)
    else 0
  have hcomp (S : ι → SmoothCcTensor g 0 0)
      (hS : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U) :
      comp S = Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (SmoothCcTensor.scalarCompOn S F hF hS) := by
    dsimp only [comp]
    rw [dite_eq_left hS]
  have hbound : ∀ (K : Set (ι → ℝ)) (c0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1))
      (r : ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ S T,
      (∀ x, scalarH1PiToContinuous g (e S) x ∈ K) →
      (∀ x, scalarH1PiToContinuous g (e T) x ∈ K) →
      e S ∈ Metric.ball c0 r → e T ∈ Metric.ball c0 r →
      dist (comp S) (comp T) ≤ C * dist (e S) (e T) := by
    intro K c0 r hK hKU
    obtain ⟨C, hC, hCbound⟩ :=
      exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball_of_range
        g F hF hU hK hKU c0 r
    refine ⟨C, hC, ?_⟩
    intro S T hS hT hbS hbT
    have hS' : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K := by
      intro x
      rw [← scalarH1PiToContinuous_apply_ccTensorToHs]
      exact hS x
    have hT' : ∀ x, (fun i => TensorRSField.scalar0 (T i).toSection x) ∈ K := by
      intro x
      rw [← scalarH1PiToContinuous_apply_ccTensorToHs]
      exact hT x
    rw [hcomp S (fun x => hKU (hS' x)), hcomp T (fun x => hKU (hT' x))]
    simpa [dist_eq_norm, ← ccTensorToHs_scalar_sub] using hCbound S T hbS hbT hS' hT'
  have hagree : ∀ S : ι → SmoothCcTensor g 0 0,
      (∀ x, scalarH1PiToContinuous g (e S) x ∈ U) →
      ∀ x, scalarH1ToContinuous g (comp S) x =
        F (scalarH1PiToContinuous g (e S) x) := by
    intro S hS x
    have hS' : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U := by
      intro x
      rw [← scalarH1PiToContinuous_apply_ccTensorToHs]
      exact hS x
    rw [hcomp S hS', scalarH1ToContinuous_apply_ccTensorToHs,
      scalarH1PiToContinuous_apply_ccTensorToHs, SmoothCcTensor.scalar0_scalarCompOn]
  obtain ⟨r, hr, C, N, hN, hRange, hEval, hCore⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_lipschitzWith_nemytskii
      e (denseRange_ccTensorToHs_piLp g 0 (by norm_num) 2)
      (scalarH1PiToContinuous g) (scalarH1PiToContinuous g).continuous
      (scalarH1ToContinuous g) (scalarH1ToContinuous g).continuous
      F hF.continuousOn hU u0 hu0 comp hbound hagree
  exact ⟨r, hr, C, N, hN, hRange, fun u x => hEval u.1 u.2 x,
    fun S hS hSU => by rw [hCore S hS, hcomp S hSU]⟩
end DifferentialGeometry.Analysis.Spectral
