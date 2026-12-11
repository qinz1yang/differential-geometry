module

public import DifferentialGeometry.Geometry.Metric.Splitting.ProductRegularity
public import DifferentialGeometry.Geometry.Metric.Approximation.ExactSplitting
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Splitting

section Cross

variable {V E H H' M N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ E H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ y : N, ENorm (TangentSpace J y)]
  [∀ y : N, ENormSMulClass ℝ (TangentSpace J y)]

theorem riemannianEDist_comp_le_of_enorm_mfderiv_eq_cross (f : M → N) (hf : ContMDiff I J 1 f)
    (hiso : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ₑ = ‖v‖ₑ) (x y : M) :
    riemannianEDist J (f x) (f y) ≤ riemannianEDist I x y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hc
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        one_ne_zero
  have heq : pathELength J (f ∘ γ) 0 1 = pathELength I γ 0 1 :=
    Manifold.pathELength_comp_eq_of_enorm_mfderiv_eq f hdiff
      (ae_of_all _ fun t => (hf (γ t)).mdifferentiableAt one_ne_zero)
      (ae_of_all _ fun t => hiso (γ t) _)
  have hle : riemannianEDist J (f x) (f y) ≤ pathELength J (f ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ) (congrArg f hγ0) (congrArg f hγ1)
      zero_le_one
  rw [heq] at hle
  exact hle.trans_lt hlen

end Cross

section Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

omit [CompleteSpace M] in
private theorem one_le_add_two : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) + 2 :=
  le_add_left (by norm_num)

theorem splittingProductMetric_enorm_mfderiv
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
      ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ (p : F × {x : M // (e x).fst = 0}) (v : TangentSpace IP p),
      ‖mfderiv IP I (splittingProductDiffeomorph g hr hnorm e) p v‖ₑ = ‖v‖ₑ := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  let _ := splittingFactor_isManifold_one g hr hnorm e
  let _ : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
    ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
  intro p v
  rw [hnorm, splittingProductDiffeomorph_metric g hr hnorm e p v v,
    ← splittingProductMetric_inner g hr hnorm e p v v, ← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

theorem splittingProductMetric_enorm_mfderiv_symm
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
      ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ (x : M) (w : TangentSpace I x),
      ‖mfderiv I IP (splittingProductDiffeomorph g hr hnorm e).symm x w‖ₑ = ‖w‖ₑ := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  let _ := splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    splittingFactor_isManifold g hr hnorm e
  let _ : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
    ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
  intro x w
  let Ψ := splittingProductDiffeomorph g hr hnorm e
  have hr0 : ((r : ℕ∞ω) + 2) ≠ 0 := by simp
  have hcomp : mfderiv IP I Ψ (Ψ.symm x) (mfderiv I IP Ψ.symm x w) = w := by
    have hd := mfderiv_comp x (Ψ.contMDiff.mdifferentiableAt hr0 (x := Ψ.symm x))
      (Ψ.symm.contMDiff.mdifferentiableAt hr0 (x := x))
    have hid : (Ψ : F × {x : M // (e x).fst = 0} → M) ∘ Ψ.symm = id :=
      funext fun y => Ψ.apply_symm_apply y
    rw [hid, mfderiv_id] at hd
    exact (congrArg (fun L => L w) hd).symm
  have h1 := splittingProductMetric_enorm_mfderiv g hr hnorm e (Ψ.symm x)
    (mfderiv I IP Ψ.symm x w)
  rw [← h1, hnorm, hnorm, hcomp]
  congr 2
  exact congrArg (fun y => g.inner y w w) (Ψ.apply_symm_apply x)

theorem splittingProductMetric_riemannianEDist
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
      ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ p q : F × {x : M // (e x).fst = 0},
      riemannianEDist IP p q = edist (toLp 2 p) (toLp 2 q) := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  let _ := splittingFactor_isManifold_one g hr hnorm e
  let _ : IsManifold IZ ((r : ℕ∞ω) + 2) {x : M // (e x).fst = 0} :=
    splittingFactor_isManifold g hr hnorm e
  let _ : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
    ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
  intro p q
  let Ψ := splittingProductDiffeomorph g hr hnorm e
  have hΨ : edist (Ψ p) (Ψ q) = edist (toLp 2 p) (toLp 2 q) := by
    rw [Approximation.splittingProductDiffeomorph_apply g hr hnorm e p,
      Approximation.splittingProductDiffeomorph_apply g hr hnorm e q]
    exact (splittingFactorProductEquiv e).edist_eq _ _
  have hM : riemannianEDist I (Ψ p) (Ψ q) = edist (toLp 2 p) (toLp 2 q) := by
    rw [← IsRiemannianManifold.out (I := I), hΨ]
  apply le_antisymm
  · have h := riemannianEDist_comp_le_of_enorm_mfderiv_eq_cross (Ψ.symm : M → _)
      (Ψ.symm.contMDiff.of_le one_le_add_two)
      (splittingProductMetric_enorm_mfderiv_symm g hr hnorm e) (Ψ p) (Ψ q)
    rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply, hM] at h
    exact h
  · rw [← hM]
    exact riemannianEDist_comp_le_of_enorm_mfderiv_eq_cross (Ψ : _ → M)
      (Ψ.contMDiff.of_le one_le_add_two)
      (splittingProductMetric_enorm_mfderiv g hr hnorm e) p q

end Splitting

end DifferentialGeometry.Geometry.Metric.Splitting
