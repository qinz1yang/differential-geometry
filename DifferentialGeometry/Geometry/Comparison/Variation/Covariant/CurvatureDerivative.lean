module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields
public import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pointwise
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.SmoothAlongExpansion
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

noncomputable section

set_option autoImplicit false

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Covariant




open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem curvDeriv_left_at
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X X' Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hX' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X' s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M)))
    (hXt : X t = X' t) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X' Y Z t := by
  classical
  obtain ⟨B, hBsm, hBnear⟩ :=
    exists_smooth_chartBasisExtension (I := I) (γ t)
  obtain ⟨c, hcsm, hcval, hcexp⟩ :=
    Derivative.exists_frame_exp (I := I) γ X t hγ hX B hBnear
  obtain ⟨c', hcsm', hcval', hcexp'⟩ :=
    Derivative.exists_frame_exp (I := I) γ X' t hγ hX' B hBnear
  have hBcurve :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (B i (γ s)) : TangentBundle I M)) := by
    intro i
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun b : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) b (B i b)) ∘ γ)
    exact (hBsm i).comp hγ
  have hcEq : ∀ i, c i t = c' i t := by
    intro i
    rw [hcval i, hcval' i, chartSectionCoord_def, chartSectionCoord_def]
    rw [chartRepAt_apply, chartRepAt_apply, hXt]
  have hscaled :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm i) (hBcurve i)
  have hscaled' :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c' i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm' i) (hBcurve i)
  have hsum :
      TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => ∑ i, c i s • B i (γ s)) Y Z t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => c i s • B i (γ s)) Y Z t := by
    simpa using curvDeriv_sum_left (I := I) g γ Finset.univ
      (fun i s => c i s • B i (γ s)) Y Z t hγ
      (fun i _ => hscaled i) hY hZ
  have hsum' :
      TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => ∑ i, c' i s • B i (γ s)) Y Z t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => c' i s • B i (γ s)) Y Z t := by
    simpa using curvDeriv_sum_left (I := I) g γ Finset.univ
      (fun i s => c' i s • B i (γ s)) Y Z t hγ
      (fun i _ => hscaled' i) hY hZ
  calc
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
        TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => ∑ i, c i s • B i (γ s)) Y Z t :=
      curvDeriv_congr (I := I) g γ hcexp
        Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => c i s • B i (γ s)) Y Z t := hsum
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => c' i s • B i (γ s)) Y Z t := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [curvDeriv_smul_left (I := I) g γ (c i)
        (fun s => B i (γ s)) Y Z t hγ
        ((hcsm i).contDiff.contDiffAt.differentiableAt (by simp))
        (hBcurve i) hY hZ]
      rw [curvDeriv_smul_left (I := I) g γ (c' i)
        (fun s => B i (γ s)) Y Z t hγ
        ((hcsm' i).contDiff.contDiffAt.differentiableAt (by simp))
        (hBcurve i) hY hZ]
      rw [hcEq i]
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => ∑ i, c' i s • B i (γ s)) Y Z t := hsum'.symm
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X' Y Z t :=
      (curvDeriv_congr (I := I) g γ hcexp'
        Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem curvDeriv_mid_at
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Y' Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hY' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y' s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M)))
    (hYt : Y t = Y' t) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y' Z t := by
  classical
  obtain ⟨B, hBsm, hBnear⟩ :=
    exists_smooth_chartBasisExtension (I := I) (γ t)
  obtain ⟨c, hcsm, hcval, hcexp⟩ :=
    Derivative.exists_frame_exp (I := I) γ Y t hγ hY B hBnear
  obtain ⟨c', hcsm', hcval', hcexp'⟩ :=
    Derivative.exists_frame_exp (I := I) γ Y' t hγ hY' B hBnear
  have hBcurve :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (B i (γ s)) : TangentBundle I M)) := by
    intro i
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun b : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) b (B i b)) ∘ γ)
    exact (hBsm i).comp hγ
  have hcEq : ∀ i, c i t = c' i t := by
    intro i
    rw [hcval i, hcval' i, chartSectionCoord_def, chartSectionCoord_def]
    rw [chartRepAt_apply, chartRepAt_apply, hYt]
  have hscaled :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm i) (hBcurve i)
  have hscaled' :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c' i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm' i) (hBcurve i)
  have hsum :
      TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => ∑ i, c i s • B i (γ s)) Z t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => c i s • B i (γ s)) Z t := by
    simpa using curvDeriv_sum_mid (I := I) g γ Finset.univ X
      (fun i s => c i s • B i (γ s)) Z t hγ hX
      (fun i _ => hscaled i) hZ
  have hsum' :
      TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => ∑ i, c' i s • B i (γ s)) Z t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => c' i s • B i (γ s)) Z t := by
    simpa using curvDeriv_sum_mid (I := I) g γ Finset.univ X
      (fun i s => c' i s • B i (γ s)) Z t hγ hX
      (fun i _ => hscaled' i) hZ
  calc
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
        TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => ∑ i, c i s • B i (γ s)) Z t :=
      curvDeriv_congr (I := I) g γ Filter.EventuallyEq.rfl hcexp
        Filter.EventuallyEq.rfl
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => c i s • B i (γ s)) Z t := hsum
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => c' i s • B i (γ s)) Z t := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [curvDeriv_smul_mid (I := I) g γ (c i) X
        (fun s => B i (γ s)) Z t hγ
        ((hcsm i).contDiff.contDiffAt.differentiableAt (by simp))
        hX (hBcurve i) hZ]
      rw [curvDeriv_smul_mid (I := I) g γ (c' i) X
        (fun s => B i (γ s)) Z t hγ
        ((hcsm' i).contDiff.contDiffAt.differentiableAt (by simp))
        hX (hBcurve i) hZ]
      rw [hcEq i]
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X
          (fun s => ∑ i, c' i s • B i (γ s)) Z t := hsum'.symm
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X Y' Z t :=
      (curvDeriv_congr (I := I) g γ Filter.EventuallyEq.rfl hcexp'
        Filter.EventuallyEq.rfl).symm

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem curvDeriv_right_at
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Z Z' : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M)))
    (hZ' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z' s) : TangentBundle I M)))
    (hZt : Z t = Z' t) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z' t := by
  classical
  obtain ⟨B, hBsm, hBnear⟩ :=
    exists_smooth_chartBasisExtension (I := I) (γ t)
  obtain ⟨c, hcsm, hcval, hcexp⟩ :=
    Derivative.exists_frame_exp (I := I) γ Z t hγ hZ B hBnear
  obtain ⟨c', hcsm', hcval', hcexp'⟩ :=
    Derivative.exists_frame_exp (I := I) γ Z' t hγ hZ' B hBnear
  have hBcurve :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (B i (γ s)) : TangentBundle I M)) := by
    intro i
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun b : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) b (B i b)) ∘ γ)
    exact (hBsm i).comp hγ
  have hcEq : ∀ i, c i t = c' i t := by
    intro i
    rw [hcval i, hcval' i, chartSectionCoord_def, chartSectionCoord_def]
    rw [chartRepAt_apply, chartRepAt_apply, hZt]
  have hscaled :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm i) (hBcurve i)
  have hscaled' :
      ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (c' i s • B i (γ s)) : TangentBundle I M)) := by
    intro i
    exact PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I)
      hγ (hcsm' i) (hBcurve i)
  have hsum :
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => ∑ i, c i s • B i (γ s)) t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => c i s • B i (γ s)) t := by
    simpa using curvDeriv_sum_right (I := I) g γ Finset.univ X Y
      (fun i s => c i s • B i (γ s)) t hγ hX hY
      (fun i _ => hscaled i)
  have hsum' :
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => ∑ i, c' i s • B i (γ s)) t =
        ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => c' i s • B i (γ s)) t := by
    simpa using curvDeriv_sum_right (I := I) g γ Finset.univ X Y
      (fun i s => c' i s • B i (γ s)) t hγ hX hY
      (fun i _ => hscaled' i)
  calc
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
        TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => ∑ i, c i s • B i (γ s)) t :=
      curvDeriv_congr (I := I) g γ Filter.EventuallyEq.rfl
        Filter.EventuallyEq.rfl hcexp
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => c i s • B i (γ s)) t := hsum
    _ = ∑ i, TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => c' i s • B i (γ s)) t := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [curvDeriv_smul_right (I := I) g γ (c i) X Y
        (fun s => B i (γ s)) t hγ
        ((hcsm i).contDiff.contDiffAt.differentiableAt (by simp))
        hX hY (hBcurve i)]
      rw [curvDeriv_smul_right (I := I) g γ (c' i) X Y
        (fun s => B i (γ s)) t hγ
        ((hcsm' i).contDiff.contDiffAt.differentiableAt (by simp))
        hX hY (hBcurve i)]
      rw [hcEq i]
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X Y
          (fun s => ∑ i, c' i s • B i (γ s)) t := hsum'.symm
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z' t :=
      (curvDeriv_congr (I := I) g γ Filter.EventuallyEq.rfl
        Filter.EventuallyEq.rfl hcexp').symm

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_congr_at
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X X' Y Y' Z Z' : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hX' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X' s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hY' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y' s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M)))
    (hZ' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z' s) : TangentBundle I M)))
    (hXt : X t = X' t) (hYt : Y t = Y' t) (hZt : Z t = Z' t) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X' Y' Z' t := by
  calc
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
        TwoParameterFields.curvDerivAlong (I := I) g γ X' Y Z t :=
      curvDeriv_left_at (I := I) g γ X X' Y Z t
        hγ hX hX' hY hZ hXt
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X' Y' Z t :=
      curvDeriv_mid_at (I := I) g γ X' Y Y' Z t
        hγ hX' hY hY' hZ hYt
    _ = TwoParameterFields.curvDerivAlong (I := I) g γ X' Y' Z' t :=
      curvDeriv_right_at (I := I) g γ X' Y' Z Z' t
        hγ hX' hY' hZ hZ' hZt

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvDeriv_restrict
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (t : Real) (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ) :
    TwoParameterFields.curvDerivAlong (I := I) g γ
        (fun s => X (γ s)) (fun s => Y (γ s)) (fun s => Z (γ s)) t =
      nablaRiemannOp (I := I) g (γ t)
        ((mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] _) (1 : Real))
        (X (γ t)) (Y (γ t)) (Z (γ t)) := by
  let cov := leviCivitaConnection (I := I) g
  let v : TangentSpace I (γ t) :=
    (mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] _) (1 : Real)
  let D : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ContMDiffSection.mk
      (smoothExtensionTangent (I := I) (γ t) v)
      (smoothExtensionTangent_contMDiff (I := I) (γ t) v)
  have hD : D (γ t) = v :=
    smoothExtensionTangent_eq (I := I) (γ t) v
  have hR :
      (fun s : Real =>
          TwoParameterFields.curvAlong (I := I) g γ
            (fun r => X (γ r)) (fun r => Y (γ r)) (fun r => Z (γ r)) s) =
        fun s : Real => riemannSec cov X Y Z (γ s) := by
    funext s
    exact riemannOp_apply_smooth (cov := cov)
      X.contMDiff Y.contMDiff Z.contMDiff
  have hRsm :
      ContMDiff I (I.prod 𝓘(Real, E)) ∞
        (T% (fun x : M => riemannSec cov X Y Z x)) :=
    riemannSec_contMDiff (cov := cov)
      X.contMDiff Y.contMDiff Z.contMDiff
  have hRcov :
      covDerivAlong (I := I) g γ
          (fun s : Real => riemannSec cov X Y Z (γ s)) t =
        cov.toFun (fun x : M => riemannSec cov X Y Z x) (γ t) v := by
    simpa [cov, v] using
      covDerivAlong_restrict_eq_leviCivita
        (I := I) g γ (fun x : M => riemannSec cov X Y Z x) t hγ
          ((hRsm (γ t)).mdifferentiableAt (by simp))
  have hXcov :
      covDerivAlong (I := I) g γ (fun s => X (γ s)) t =
        (covApply cov D X) (γ t) := by
    rw [covDerivAlong_restrict_eq_leviCivita
      (I := I) g γ (fun x => X x) t hγ
        ((X.contMDiff (γ t)).mdifferentiableAt (by simp))]
    change cov.toFun X (γ t) v = cov.toFun X (γ t) (D (γ t))
    rw [hD]
  have hYcov :
      covDerivAlong (I := I) g γ (fun s => Y (γ s)) t =
        (covApply cov D Y) (γ t) := by
    rw [covDerivAlong_restrict_eq_leviCivita
      (I := I) g γ (fun x => Y x) t hγ
        ((Y.contMDiff (γ t)).mdifferentiableAt (by simp))]
    change cov.toFun Y (γ t) v = cov.toFun Y (γ t) (D (γ t))
    rw [hD]
  have hZcov :
      covDerivAlong (I := I) g γ (fun s => Z (γ s)) t =
        (covApply cov D Z) (γ t) := by
    rw [covDerivAlong_restrict_eq_leviCivita
      (I := I) g γ (fun x => Z x) t hγ
        ((Z.contMDiff (γ t)).mdifferentiableAt (by simp))]
    change cov.toFun Z (γ t) v = cov.toFun Z (γ t) (D (γ t))
    rw [hD]
  have hDXsm :
      ContMDiff I (I.prod 𝓘(Real, E)) ∞ (T% (covApply cov D X)) :=
    covApply_contMDiff (cov := cov) D.contMDiff X.contMDiff
  have hDYsm :
      ContMDiff I (I.prod 𝓘(Real, E)) ∞ (T% (covApply cov D Y)) :=
    covApply_contMDiff (cov := cov) D.contMDiff Y.contMDiff
  have hDZsm :
      ContMDiff I (I.prod 𝓘(Real, E)) ∞ (T% (covApply cov D Z)) :=
    covApply_contMDiff (cov := cov) D.contMDiff Z.contMDiff
  change TwoParameterFields.curvDerivAlong (I := I) g γ
      (fun s => X (γ s)) (fun s => Y (γ s)) (fun s => Z (γ s)) t =
    nablaRiemannOp (I := I) g (γ t) v (X (γ t)) (Y (γ t)) (Z (γ t))
  rw [show v = D (γ t) from hD.symm, nablaRiemannOp_sec]
  rw [show leviCivitaConnection (I := I) g = cov from rfl]
  unfold TwoParameterFields.curvDerivAlong
  rw [hR, hRcov]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [hXcov, hYcov, hZcov]
  rw [riemannOp_apply_smooth (cov := cov) hDXsm Y.contMDiff Z.contMDiff]
  rw [riemannOp_apply_smooth (cov := cov) X.contMDiff hDYsm Z.contMDiff]
  rw [riemannOp_apply_smooth (cov := cov) X.contMDiff Y.contMDiff hDZsm]
  rw [← hD]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvDeriv_eq_nabla
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      nablaRiemannOp (I := I) g (γ t)
        ((mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] _) (1 : Real))
        (X t) (Y t) (Z t) := by
  let X₀ : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ContMDiffSection.mk
      (smoothExtensionTangent (I := I) (γ t) (X t))
      (smoothExtensionTangent_contMDiff (I := I) (γ t) (X t))
  let Y₀ : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ContMDiffSection.mk
      (smoothExtensionTangent (I := I) (γ t) (Y t))
      (smoothExtensionTangent_contMDiff (I := I) (γ t) (Y t))
  let Z₀ : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ContMDiffSection.mk
      (smoothExtensionTangent (I := I) (γ t) (Z t))
      (smoothExtensionTangent_contMDiff (I := I) (γ t) (Z t))
  have hX₀ :
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (X₀ (γ s)) : TangentBundle I M)) := by
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun x : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) x (X₀ x)) ∘ γ)
    exact X₀.contMDiff.comp hγ
  have hY₀ :
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (Y₀ (γ s)) : TangentBundle I M)) := by
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun x : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) x (Y₀ x)) ∘ γ)
    exact Y₀.contMDiff.comp hγ
  have hZ₀ :
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (γ s) (Z₀ (γ s)) : TangentBundle I M)) := by
    change ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) ∞
      ((fun x : M => TotalSpace.mk' E
        (E := (TangentSpace I : M -> Type _)) x (Z₀ x)) ∘ γ)
    exact Z₀.contMDiff.comp hγ
  have hXval : X t = X₀ (γ t) :=
    (smoothExtensionTangent_eq (I := I) (γ t) (X t)).symm
  have hYval : Y t = Y₀ (γ t) :=
    (smoothExtensionTangent_eq (I := I) (γ t) (Y t)).symm
  have hZval : Z t = Z₀ (γ t) :=
    (smoothExtensionTangent_eq (I := I) (γ t) (Z t)).symm
  calc
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
        TwoParameterFields.curvDerivAlong (I := I) g γ
          (fun s => X₀ (γ s)) (fun s => Y₀ (γ s))
          (fun s => Z₀ (γ s)) t :=
      curvDeriv_congr_at (I := I) g γ
        X (fun s => X₀ (γ s)) Y (fun s => Y₀ (γ s))
        Z (fun s => Z₀ (γ s)) t hγ hX hX₀ hY hY₀ hZ hZ₀
        hXval hYval hZval
    _ = nablaRiemannOp (I := I) g (γ t)
          ((mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] _) (1 : Real))
          (X₀ (γ t)) (Y₀ (γ t)) (Z₀ (γ t)) :=
      curvDeriv_restrict (I := I) g γ X₀ Y₀ Z₀ t hγ
    _ = nablaRiemannOp (I := I) g (γ t)
          ((mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] _) (1 : Real))
          (X t) (Y t) (Z t) := by
      rw [← hXval, ← hYval, ← hZval]




end DifferentialGeometry.Geometry.Comparison.Variation.Covariant

end
