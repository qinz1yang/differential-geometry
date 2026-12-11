module

public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChristoffelContraction
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Coordinates.Connection
open scoped _root_.Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem hasDerivAt_christoffelSymbol_of_inverseMetric_and_connectionDifference_variation
    {Idx : Type*} [Fintype Idx]
    {cov : Real → CovariantDerivative I E (TangentSpace I)}
    {frame : Idx → (x : M) → TangentSpace I x}
    {u : Set M} (hframe : IsLocalFrameOn I E 1 frame u)
    {x : M} (i j k : Idx)
    {J : Set Real} {t : Real}
    {gInv : Real → M → Idx → Idx → Real}
    {B : Real → M → Idx → Idx → Idx → Real}
    {gInvDt : Idx → Idx → Real}
    {BDot : Idx → Idx → Idx → Real}
    (hInv : ∀ a b,
      HasDerivWithinAt (fun s => gInv s x a b) (gInvDt a b) J t)
    (hB : ∀ a b c,
      HasDerivWithinAt (fun s => B s x a b c) (BDot a b c) J t)
    (hChrist : ∀ s a b c,
      christoffelSymbolInFrame (cov s) frame hframe x a b c -
          christoffelSymbolInFrame (cov t) frame hframe x a b c =
        ∑ l : Idx, gInv s x c l * B s x a b l) :
    HasDerivWithinAt
      (fun s => christoffelSymbolInFrame (cov s) frame hframe x i j k)
      (Finset.univ.sum (fun l : Idx =>
        gInvDt k l * B t x i j l + gInv t x k l * BDot i j l))
      J t := by
  classical
  let gamma : Real → Real := fun s =>
    christoffelSymbolInFrame (cov s) frame hframe x i j k
  let gamma0 : Real := gamma t
  have hEq :
      (fun s => gamma s - gamma0) =
        fun s => Finset.univ.sum (fun l : Idx => gInv s x k l * B s x i j l) := by
    funext s
    exact hChrist s i j k
  have hsub : HasDerivWithinAt (fun s => gamma s - gamma0)
      (Finset.univ.sum (fun l : Idx =>
        gInvDt k l * B t x i j l + gInv t x k l * BDot i j l)) J t := by
    rw [hEq]
    refine (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun l s => gInv s x k l * B s x i j l)
      (A' := fun l => gInvDt k l * B t x i j l + gInv t x k l * BDot i j l)
      (s := J) (x := t)
      (fun l _ => (hInv k l).mul (hB i j l))).congr_deriv ?_
    simp [Finset.sum_add_distrib]
  have hplus := hsub.add_const gamma0
  refine hplus.congr ?_ ?_
  · intro s _
    ring
  · ring

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

open Set Filter _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped _root_.Topology _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [IsManifold I 1 M] in
theorem hasDerivWithinAt_chartChristoffelContraction
    (g : ℝ → SmoothRiemannianMetric I M) (β : M) (P Q y : ℝ → E) (P' Q' y' : E)
    {J : Set ℝ} {t : ℝ}
    (huniqJ : UniqueDiffOn ℝ J) (htJ : t ∈ J)
    (hy₀ : y t ∈ interior (extChartAt I β).target)
    (hP : HasDerivWithinAt P P' J t) (hQ : HasDerivWithinAt Q Q' J t)
    (hy : HasDerivWithinAt y y' J t)
    (hjoint : ∀ i j k, ContDiffWithinAt ℝ 2
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, y t)) :
    HasDerivWithinAt (fun r => chartChristoffelContraction (I := I) (g r) β (P r) (Q r) (y r))
      (chartChristoffelContraction (I := I) (g t) β P' (Q t) (y t)
       + chartChristoffelContraction (I := I) (g t) β (P t) Q' (y t)
       + fderiv ℝ (chartChristoffelContraction (I := I) (g t) β (P t) (Q t)) (y t) y'
       + (∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t)
                * chartCoord (E := E) i (P t) * chartCoord (E := E) j (Q t))
            • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) J t := by
  classical
  have huniqJt : UniqueDiffWithinAt ℝ J t := huniqJ t htJ
  have hy₀' : y t ∈ interior (extChartAt I β).target := hy₀
  have hS : interior (extChartAt I β).target ∈ 𝓝 (y t) :=
    isOpen_interior.mem_nhds hy₀'
  have hterm : ∀ i j k : Fin (Module.finrank ℝ E),
      HasDerivWithinAt
        (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y r))
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t
          + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) y') J t := by
    intro i j k
    set L : (ℝ × E) →L[ℝ] ℝ := fderivWithin ℝ
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) (t, y t) with hLdef
    have hΘ : HasFDerivWithinAt
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) β i j k p.2) L
        (J ×ˢ interior (extChartAt I β).target) (t, y t) :=
      (hjoint i j k).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
    have hchain : HasDerivWithinAt
        (fun r => (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) β i j k p.2) (r, y r))
        (L (1, 0) + L (0, y')) J t := by
      have htend : Filter.Tendsto (fun r : ℝ => (r, y r)) (𝓝[J] t)
          (𝓝[J ×ˢ interior (extChartAt I β).target] (t, y t)) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr hS]
        exact Filter.tendsto_id.prodMk hy.continuousWithinAt
      have hφ : HasFDerivWithinAt (fun r : ℝ => (r, y r))
          (ContinuousLinearMap.toSpanSingleton ℝ (((1 : ℝ), y') : ℝ × E)) J t :=
        ((hasDerivWithinAt_id t J).prodMk hy).hasFDerivWithinAt
      have hcomp := hΘ.comp_of_tendsto t hφ htend
      refine hcomp.hasDerivWithinAt.congr_deriv ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      rw [show (((1 : ℝ), y') : ℝ × E) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), y') by simp, map_add]
    have hslice1 : HasDerivWithinAt
        (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) (L (1, 0)) J t := by
      have hφ : HasDerivWithinAt (fun r : ℝ => (r, y t)) (((1 : ℝ), (0 : E))) J t :=
        (hasDerivWithinAt_id t J).prodMk ((hasDerivAt_const t (y t)).hasDerivWithinAt)
      exact hΘ.comp_hasDerivWithinAt t hφ (fun s hs => Set.mk_mem_prod hs hy₀')
    have hL10 : L (1, 0) =
        derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t :=
      (hslice1.derivWithin huniqJt).symm
    have hslice2 : HasFDerivWithinAt
        (fun u : E => ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k u)
        (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (interior (extChartAt I β).target) (y t) := by
      have hφ : HasFDerivWithinAt (fun u : E => (t, u))
          (ContinuousLinearMap.inr ℝ ℝ E) (interior (extChartAt I β).target) (y t) :=
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (y t)).hasFDerivWithinAt
      exact hΘ.comp (y t) hφ (fun u hu => ⟨htJ, hu⟩)
    have hfd : fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) =
        L.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      ((hasFDerivWithinAt_of_mem_nhds hS).mp hslice2).fderiv
    have hL0 : L (0, y') =
        fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) y' := by
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    refine hchain.congr_deriv ?_
    rw [hL10, hL0]
  have hsumk : ∀ k : Fin (Module.finrank ℝ E),
      HasDerivWithinAt
        (fun r => (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y r) *
              chartCoord (E := E) i (P r) * chartCoord (E := E) j (Q r))
          • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
        ((∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ((derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t
              + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) y')
              * chartCoord (E := E) i (P t) * chartCoord (E := E) j (Q t)
              + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i P'
                * chartCoord (E := E) j (Q t)
              + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i (P t)
                * chartCoord (E := E) j Q'))
          • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) J t := by
    intro k
    have hinner : HasDerivWithinAt
        (fun r => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y r) *
              chartCoord (E := E) i (P r) * chartCoord (E := E) j (Q r))
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ((derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t
              + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) y')
              * chartCoord (E := E) i (P t) * chartCoord (E := E) j (Q t)
              + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i P'
                * chartCoord (E := E) j (Q t)
              + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i (P t)
                * chartCoord (E := E) j Q')) J t := by
      refine HasDerivWithinAt.fun_sum (fun i _ => ?_)
      refine HasDerivWithinAt.fun_sum (fun j _ => ?_)
      refine ((hterm i j k).mul (hasDerivWithinAt_chartCoord_comp (E := E) hP i)).mul
        (hasDerivWithinAt_chartCoord_comp (E := E) hQ j) |>.congr_deriv ?_
      simp only [Pi.mul_apply]
      ring
    simpa only [Finset.sum_apply] using
      hinner.smul_const (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
  have hsum : HasDerivWithinAt
      (fun r => ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y r) *
                chartCoord (E := E) i (P r) * chartCoord (E := E) j (Q r))
            • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      (∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ((derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y t)) J t
                + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k) (y t) y')
                * chartCoord (E := E) i (P t) * chartCoord (E := E) j (Q t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i P'
                  * chartCoord (E := E) j (Q t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) (g t) β i j k (y t) * chartCoord (E := E) i (P t)
                  * chartCoord (E := E) j Q'))
            • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) J t := by
    refine HasDerivWithinAt.fun_sum (fun k _ => ?_)
    exact hsumk k
  have hfuneq : (fun r => chartChristoffelContraction (I := I) (g r) β (P r) (Q r) (y r))
      = fun r => ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (g r) β i j k (y r) *
                chartCoord (E := E) i (P r) * chartCoord (E := E) j (Q r))
            • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    funext r
    rw [chartChristoffelContraction_def]
  rw [hfuneq]
  refine hsum.congr_deriv ?_
  rw [chartChristoffelContraction_def, chartChristoffelContraction_def,
    DifferentialGeometry.Geometry.Curvature.chartChristoffelContraction_fderiv_apply
      (I := I) (g t) β (y t) hy₀' (P t) (Q t) y']
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← add_smul, ← add_smul, ← add_smul]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end DifferentialGeometry.Geometry.Connection
