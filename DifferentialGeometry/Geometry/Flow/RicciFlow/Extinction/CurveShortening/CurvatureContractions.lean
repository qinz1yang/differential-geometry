module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions
import all DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions
public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.DerivativeEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.HigherDerivativeEvolution

open DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem eval_ricci_zero (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (i j k : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval c G W (.ricci 0 ![i, j] k) x t =
      let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
      G.ricciAt t (c.lift x t) (vec2 (Z i) (Z j)) *
        (G.metric t).inner (c.lift x t) (Z k) (W x t) := by
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind.field, iterCov]
  congr 1
  apply congrArg (G.ricciAt t (c.lift x t))
  funext l
  fin_cases l <;> rfl

omit [I.Boundaryless] in
private theorem eval_ricci_one (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (i j k l : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval c G W (.ricci 1 ![i, j, k] l) x t =
      let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (Z i) (Z j) (Z k) *
        (G.metric t).inner (c.lift x t) (Z l) (W x t) := by
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind.field, iterCov]
  erw [covStep_apply]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection]
  congr 1
  congr 1
  funext l
  fin_cases l <;> rfl

omit [I.Boundaryless] in
private theorem eval_riemann_last (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (i j k : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval c G W (.tensor .riemann 0 3 ![i, j, k, 0]) x t =
      let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
      G.rm04At t (c.lift x t) (vec4 (Z i) (Z j) (Z k) (W x t)) := by
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind.field, iterCov]
  apply congrArg (G.rm04At t (c.lift x t))
  funext l
  fin_cases l <;> rfl

omit [I.Boundaryless] in
private theorem eval_nablaRicci_last (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (i j : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval c G W (.tensor .ricci 1 2 ![i, j, 0]) x t =
      let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (Z i) (Z j) (W x t) := by
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind.field, iterCov]
  erw [covStep_apply]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection]
  congr 1
  funext l
  fin_cases l <;> rfl

omit [I.Boundaryless] in
private theorem eval_nablaRicci_first (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (i j : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval c G W (.tensor .ricci 1 0 ![0, i, j]) x t =
      let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (W x t) (Z i) (Z j) := by
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind.field, iterCov]
  erw [covStep_apply]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection]
  congr 1
  funext l
  fin_cases l <;> rfl

variable [CompleteSpace E] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}

private theorem curvature_forcing_zero_eval
    (B : RicciBackground (I := I) (M := M) D a b) (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (W : c.Field (I := I)) (x t : ℝ) (ht : t ∈ Icc s u) :
    let g := B.family.metric
    (g t).inner (c.lift x t)
      (c.Dt g (Icc s u) (c.curvatureVector g) x t - c.iteratedDs g 2 (c.curvatureVector g) x t) (W x t) =
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion 0) x t := by
  dsimp only
  rw [c.Dt_curvatureVector B hsu hwindow hc x t ht]
  simp only [map_sub, map_add, sub_apply, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.inner_riemannVector_eq_rm04 B.family, rfs_csf_connection B t (hwindow ht),
    c.ds_q B.family hc.smooth hc.immersed x t ht,
    c.ds_ricciTangent B.family hc.smooth hc.immersed x t ht]
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, eval_ricci_zero, eval_ricci_one,
    eval_riemann_last, eval_nablaRicci_last, eval_nablaRicci_first]
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs_unitTangent_succ]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvatureSq, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq]
  simp only [Function.iterate_zero, Function.iterate_succ_apply', id_eq]
  ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem curvature_forcing_increment_eval (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M)
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (W : c.Field (I := I)) (m : ℕ) (x t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c G W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingIncrement m) x t =
      let g := G.metric
      let V := fun j => c.iteratedDs g j (c.curvatureVector g)
      c.q G x t * (g t).inner (c.lift x t) (V (m + 1) x t) (W x t) +
      G.rm04At t (c.lift x t) (vec4 (c.curvatureVector g x t) (c.unitTangent g x t) (V m x t) (W x t)) -
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (c.unitTangent g x t) (V m x t) (W x t) -
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (V m x t) (c.unitTangent g x t) (W x t) +
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t (c.lift x t) (W x t) (c.unitTangent g x t) (V m x t) := by
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingIncrement, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, eval_ricci_zero,
    eval_riemann_last, eval_nablaRicci_last, eval_nablaRicci_first]
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.eval, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs_unitTangent_succ]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvatureSq, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq]
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs, Function.iterate_zero, id_eq]
  ring

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvature_forcing_eq_expansion
    (B : RicciBackground (I := I) (M := M) D a b) (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (m : ℕ) (W : c.Field (I := I)) (hW : W.SmoothOn (I := I) (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    let g := B.family.metric
    (g t).inner (c.lift x t)
      (c.Dt g (Icc s u) (c.iteratedDs g m (c.curvatureVector g)) x t -
        c.iteratedDs g (m + 2) (c.curvatureVector g) x t) (W x t) =
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion m) x t := by
  induction m generalizing W x t with
  | zero => exact curvature_forcing_zero_eval B hsu hwindow c hc W x t ht
  | succ m ih =>
    let g := B.family.metric
    let V := fun j => c.iteratedDs g j (c.curvatureVector g)
    let R : ℕ → c.Field (I := I) := fun j y τ => c.Dt g (Icc s u) (V j) y τ - V (j + 2) y τ
    have hJ : Icc s u ⊆ D.regular := fun τ hτ => B.regular (hwindow hτ)
    have hDW := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_Ds g B.smooth hJ (uniqueDiffOn_Icc hsu)
      c hc.smooth hc.immersed W hW
    have hWslice : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun y => (⟨c.lift y t, W y t⟩ : TangentBundle I M)) :=
      fun y => contMDiffWithinAt_univ.mp (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.space_slice_contMDiffWithinAt c _ W hW y t ht)
    have heq : (fun y => (g t).inner (c.lift y t) (R m y t) (W y t)) =
        fun y => DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion m) y t := by
      funext y
      exact ih W hW y t ht
    have hds : c.ds g (fun y τ => (g τ).inner (c.lift y τ) (R m y τ) (W y τ)) x t =
        c.ds g (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion m)) x t := by
      dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ds]
      rw [heq]
    have hforce := c.iteratedDs_curvature_forcing_pairing_succ B hsu hwindow hc W hW m x t ht
    change (g t).inner (c.lift x t) (R (m + 1) x t) (W x t) = _ at hforce
    rw [hds, ih (c.Ds g W) hDW x t ht] at hforce
    have hexp := DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.ds_evalExpansion c B.family hc.smooth hc.immersed W t ht
      hWslice (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion m) x
    rw [hexp] at hforce
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion, DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion, List.map_append, List.sum_append]
    change (g t).inner (c.lift x t) (R (m + 1) x t) (W x t) =
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W
        (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.derivativeExpansion (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingExpansion m)) x t +
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureContraction.evalExpansion c B.family W (DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.curvatureForcingIncrement m) x t
    rw [curvature_forcing_increment_eval c B.family W m x t]
    exact hforce.trans (by ring)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
