module

public import DifferentialGeometry.Analysis.Sobolev.AddCircle.Composition
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

noncomputable section
open Set
open scoped Manifold ContDiff BigOperators NNReal ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*} [Fintype ι]

theorem exists_scalarHs_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)) u0)) ⊆ U) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → Tensor.SobolevScale.TensorHs g 0 0 ((k : ℝ) + 1),
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((k : ℝ) + 1) (S i)), hS⟩ =
            Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  obtain ⟨N, hNcont, hNeval, hNlip, hNcore⟩ := exists_continuous_nemytskii g k F hF hU
  obtain ⟨r, hr, C, hRange, hLip⟩ := hNlip u0 hu0
  refine ⟨r, hr, C, fun u => N u, ?_, hRange, ?_, ?_⟩
  · intro u v
    simpa [Subtype.edist_eq] using hLip u.2 v.2
  · intro u x
    exact hNeval u (hRange u u.2) x
  · intro S hS hSU
    exact hNcore S hSU

private theorem exists_scalar_composition_on_ball_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) {σ : ℝ} (hσ : σ = (k : ℝ) + 1)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 σ))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)) u0)) ⊆ U) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → Tensor.SobolevScale.TensorHs g 0 0 σ,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 σ (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 σ (S i)), hS⟩ =
            Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  subst σ
  exact exists_scalarHs_composition_on_ball g k F hF hU u0 hu0

theorem exists_scalarH2_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ 2)) u0)) ⊆ U) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → Tensor.SobolevScale.TensorHs g 0 0 2,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 2 (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 2 (S i)), hS⟩ =
            Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 2 (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  exact exists_scalar_composition_on_ball_of_order g 1 (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1)
    F hF hU u0 hu0

end AddCircle
