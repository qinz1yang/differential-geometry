module

public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

theorem edist_le_mul_pathELength_of_enorm_mfderiv_le
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    [∀ x : M, ENorm (TangentSpace I x)]
    [∀ y : N, ENorm (TangentSpace J y)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    [∀ y : N, ENormSMulClass ℝ (TangentSpace J y)]
    {f : M → N} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I J 1 f U)
    {γ : ℝ → M} {a b C : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hγU : Set.MapsTo γ (Set.Icc a b) U)
    (hbound : ∀ t ∈ Set.Ioo a b, ∀ v : TangentSpace I (γ t),
      ‖mfderiv I J f (γ t) v‖ₑ ≤ ENNReal.ofReal C * ‖v‖ₑ) :
    Manifold.riemannianEDist J (f (γ a)) (f (γ b)) ≤
      ENNReal.ofReal C * Manifold.pathELength I γ a b := by
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (f ∘ γ) (Set.Icc a b) :=
    hf.comp hγ hγU
  have hle' : Manifold.pathELength J (f ∘ γ) a b ≤
      (↑(NNReal.mk C hC) : ENNReal) * Manifold.pathELength I γ a b := by
    exact Manifold.pathELength_comp_le_of_enorm_mfderiv_le
      (I := I) (J := J) f (NNReal.mk C hC)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hf.contMDiffAt (hU.mem_nhds (hγU ⟨ht.1.le, ht.2.le⟩))).mdifferentiableAt one_ne_zero)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
        rw [show (↑(NNReal.mk C hC) : ENNReal) = ENNReal.ofReal C from
          (ENNReal.ofReal_eq_coe_nnreal hC).symm]
        exact hbound t ht _)
  have hle : Manifold.pathELength J (f ∘ γ) a b ≤
      ENNReal.ofReal C * Manifold.pathELength I γ a b := by
    simpa only [ENNReal.ofReal_eq_coe_nnreal hC] using hle'
  calc
    Manifold.riemannianEDist J (f (γ a)) (f (γ b)) ≤
        Manifold.pathELength J (f ∘ γ) a b :=
      Manifold.riemannianEDist_le_pathELength hcomp (by simp) (by simp) hab
    _ ≤ ENNReal.ofReal C * Manifold.pathELength I γ a b := by
      simpa only [ENNReal.ofReal_eq_coe_nnreal hC] using hle

end DifferentialGeometry.Geometry.Metric
