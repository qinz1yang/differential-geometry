module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.InnerProduct
public import DifferentialGeometry.Analysis.ODE.IndexForm.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] InnerProductSpace.toNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private noncomputable def lIndexPotential
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) : E → E → Real :=
  let t := T - s ^ 2
  let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  let Rm := S.rm04 t (alpha s)
  let Hess := hessianSec (I := I) (S.connection t)
    (metricCov_smooth (I := I) (S.metric t)) (S.scalar t)
    (scalarSmoothOfSolution (I := I) S t) (alpha s)
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.connection t) (S.ricci t) (alpha s)
  fun Y W =>
    - (1 / 2 : Real) * Rm (vec4 Y v v W) +
      s ^ 2 * Hess (vec2 Y W) +
      s * (N (vec3 v Y W) - N (vec3 Y v W) - N (vec3 W v Y))

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lIndexPotential_smul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s c : Real) (Y W : E) :
    lIndexPotential S T alpha s (c • Y) (c • W) =
      c ^ 2 * lIndexPotential S T alpha s Y W := by
  let t := T - s ^ 2
  let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  let Rm := S.rm04 t (alpha s)
  let Hess := hessianSec (I := I) (S.connection t)
    (metricCov_smooth (I := I) (S.metric t)) (S.scalar t)
    (scalarSmoothOfSolution (I := I) S t) (alpha s)
  let N := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.connection t) (S.ricci t) (alpha s)
  change - (1 / 2 : Real) * Rm (vec4 (c • Y) v v (c • W)) +
      s ^ 2 * Hess (vec2 (c • Y) (c • W)) +
      s * (N (vec3 v (c • Y) (c • W)) - N (vec3 (c • Y) v (c • W)) -
        N (vec3 (c • W) v (c • Y))) =
    c ^ 2 * (- (1 / 2 : Real) * Rm (vec4 Y v v W) +
      s ^ 2 * Hess (vec2 Y W) +
      s * (N (vec3 v Y W) - N (vec3 Y v W) - N (vec3 W v Y)))
  have hRm : Rm (vec4 (c • Y) v v (c • W)) = c ^ 2 * Rm (vec4 Y v v W) := by
    have h1 : Rm (vec4 (c • Y) v v (c • W)) =
        Rm (Function.update (vec4 (I := I) 0 v v (c • W)) 0 (c • Y)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : Rm (vec4 Y v v (c • W)) =
        Rm (Function.update (vec4 (I := I) 0 v v (c • W)) 0 Y) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := Rm.map_update_smul (vec4 (I := I) 0 v v (c • W)) 0 c Y
    have hc : Rm (vec4 (c • Y) v v (c • W)) = c * Rm (vec4 Y v v (c • W)) := by
      calc
        Rm (vec4 (c • Y) v v (c • W)) =
            Rm (Function.update (vec4 (I := I) 0 v v (c • W)) 0 (c • Y)) := h1
        _ = c • Rm (Function.update (vec4 (I := I) 0 v v (c • W)) 0 Y) := h
        _ = c • Rm (vec4 Y v v (c • W)) := congrArg (fun z => c • z) h2.symm
        _ = c * Rm (vec4 Y v v (c • W)) := by rw [smul_eq_mul]
    have h3 : Rm (vec4 Y v v (c • W)) =
        Rm (Function.update (vec4 (I := I) Y v v 0) 3 (c • W)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h4 : Rm (vec4 Y v v W) =
        Rm (Function.update (vec4 (I := I) Y v v 0) 3 W) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h' := Rm.map_update_smul (vec4 (I := I) Y v v 0) 3 c W
    have hc' : Rm (vec4 Y v v (c • W)) = c * Rm (vec4 Y v v W) := by
      calc
        Rm (vec4 Y v v (c • W)) =
            Rm (Function.update (vec4 (I := I) Y v v 0) 3 (c • W)) := h3
        _ = c • Rm (Function.update (vec4 (I := I) Y v v 0) 3 W) := h'
        _ = c • Rm (vec4 Y v v W) := congrArg (fun z => c • z) h4.symm
        _ = c * Rm (vec4 Y v v W) := by rw [smul_eq_mul]
    rw [hc, hc']
    ring
  have hHess : Hess (vec2 (c • Y) (c • W)) = c ^ 2 * Hess (vec2 Y W) := by
    have h1 : Hess (vec2 (c • Y) (c • W)) =
        Hess (Function.update (vec2 (I := I) 0 (c • W)) 0 (c • Y)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : Hess (vec2 Y (c • W)) =
        Hess (Function.update (vec2 (I := I) 0 (c • W)) 0 Y) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := Hess.map_update_smul (vec2 (I := I) 0 (c • W)) 0 c Y
    have hc : Hess (vec2 (c • Y) (c • W)) = c * Hess (vec2 Y (c • W)) := by
      calc
        Hess (vec2 (c • Y) (c • W)) =
            Hess (Function.update (vec2 (I := I) 0 (c • W)) 0 (c • Y)) := h1
        _ = c • Hess (Function.update (vec2 (I := I) 0 (c • W)) 0 Y) := h
        _ = c • Hess (vec2 Y (c • W)) := congrArg (fun z => c • z) h2.symm
        _ = c * Hess (vec2 Y (c • W)) := by rw [smul_eq_mul]
    have h3 : Hess (vec2 Y (c • W)) =
        Hess (Function.update (vec2 (I := I) Y 0) 1 (c • W)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h4 : Hess (vec2 Y W) =
        Hess (Function.update (vec2 (I := I) Y 0) 1 W) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h' := Hess.map_update_smul (vec2 (I := I) Y 0) 1 c W
    have hc' : Hess (vec2 Y (c • W)) = c * Hess (vec2 Y W) := by
      calc
        Hess (vec2 Y (c • W)) =
            Hess (Function.update (vec2 (I := I) Y 0) 1 (c • W)) := h3
        _ = c • Hess (Function.update (vec2 (I := I) Y 0) 1 W) := h'
        _ = c • Hess (vec2 Y W) := congrArg (fun z => c • z) h4.symm
        _ = c * Hess (vec2 Y W) := by rw [smul_eq_mul]
    rw [hc, hc']
    ring
  have hN1 : N (vec3 v (c • Y) (c • W)) = c ^ 2 * N (vec3 v Y W) := by
    have h1 : N (vec3 v (c • Y) (c • W)) =
        N (Function.update (vec3 (I := I) v 0 (c • W)) 1 (c • Y)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : N (vec3 v Y (c • W)) =
        N (Function.update (vec3 (I := I) v 0 (c • W)) 1 Y) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := N.map_update_smul (vec3 (I := I) v 0 (c • W)) 1 c Y
    have hc : N (vec3 v (c • Y) (c • W)) = c * N (vec3 v Y (c • W)) := by
      calc
        N (vec3 v (c • Y) (c • W)) =
            N (Function.update (vec3 (I := I) v 0 (c • W)) 1 (c • Y)) := h1
        _ = c • N (Function.update (vec3 (I := I) v 0 (c • W)) 1 Y) := h
        _ = c • N (vec3 v Y (c • W)) := congrArg (fun z => c • z) h2.symm
        _ = c * N (vec3 v Y (c • W)) := by rw [smul_eq_mul]
    have h3 : N (vec3 v Y (c • W)) =
        N (Function.update (vec3 (I := I) v Y 0) 2 (c • W)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h4 : N (vec3 v Y W) =
        N (Function.update (vec3 (I := I) v Y 0) 2 W) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h' := N.map_update_smul (vec3 (I := I) v Y 0) 2 c W
    have hc' : N (vec3 v Y (c • W)) = c * N (vec3 v Y W) := by
      calc
        N (vec3 v Y (c • W)) =
            N (Function.update (vec3 (I := I) v Y 0) 2 (c • W)) := h3
        _ = c • N (Function.update (vec3 (I := I) v Y 0) 2 W) := h'
        _ = c • N (vec3 v Y W) := congrArg (fun z => c • z) h4.symm
        _ = c * N (vec3 v Y W) := by rw [smul_eq_mul]
    rw [hc, hc']
    ring
  have hN2 : N (vec3 (c • Y) v (c • W)) = c ^ 2 * N (vec3 Y v W) := by
    have h1 : N (vec3 (c • Y) v (c • W)) =
        N (Function.update (vec3 (I := I) 0 v (c • W)) 0 (c • Y)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : N (vec3 Y v (c • W)) =
        N (Function.update (vec3 (I := I) 0 v (c • W)) 0 Y) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := N.map_update_smul (vec3 (I := I) 0 v (c • W)) 0 c Y
    have hc : N (vec3 (c • Y) v (c • W)) = c * N (vec3 Y v (c • W)) := by
      calc
        N (vec3 (c • Y) v (c • W)) =
            N (Function.update (vec3 (I := I) 0 v (c • W)) 0 (c • Y)) := h1
        _ = c • N (Function.update (vec3 (I := I) 0 v (c • W)) 0 Y) := h
        _ = c • N (vec3 Y v (c • W)) := congrArg (fun z => c • z) h2.symm
        _ = c * N (vec3 Y v (c • W)) := by rw [smul_eq_mul]
    have h3 : N (vec3 Y v (c • W)) =
        N (Function.update (vec3 (I := I) Y v 0) 2 (c • W)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h4 : N (vec3 Y v W) =
        N (Function.update (vec3 (I := I) Y v 0) 2 W) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h' := N.map_update_smul (vec3 (I := I) Y v 0) 2 c W
    have hc' : N (vec3 Y v (c • W)) = c * N (vec3 Y v W) := by
      calc
        N (vec3 Y v (c • W)) =
            N (Function.update (vec3 (I := I) Y v 0) 2 (c • W)) := h3
        _ = c • N (Function.update (vec3 (I := I) Y v 0) 2 W) := h'
        _ = c • N (vec3 Y v W) := congrArg (fun z => c • z) h4.symm
        _ = c * N (vec3 Y v W) := by rw [smul_eq_mul]
    rw [hc, hc']
    ring
  have hN3 : N (vec3 (c • W) v (c • Y)) = c ^ 2 * N (vec3 W v Y) := by
    have h1 : N (vec3 (c • W) v (c • Y)) =
        N (Function.update (vec3 (I := I) 0 v (c • Y)) 0 (c • W)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : N (vec3 W v (c • Y)) =
        N (Function.update (vec3 (I := I) 0 v (c • Y)) 0 W) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := N.map_update_smul (vec3 (I := I) 0 v (c • Y)) 0 c W
    have hc : N (vec3 (c • W) v (c • Y)) = c * N (vec3 W v (c • Y)) := by
      calc
        N (vec3 (c • W) v (c • Y)) =
            N (Function.update (vec3 (I := I) 0 v (c • Y)) 0 (c • W)) := h1
        _ = c • N (Function.update (vec3 (I := I) 0 v (c • Y)) 0 W) := h
        _ = c • N (vec3 W v (c • Y)) := congrArg (fun z => c • z) h2.symm
        _ = c * N (vec3 W v (c • Y)) := by rw [smul_eq_mul]
    have h3 : N (vec3 W v (c • Y)) =
        N (Function.update (vec3 (I := I) W v 0) 2 (c • Y)) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h4 : N (vec3 W v Y) =
        N (Function.update (vec3 (I := I) W v 0) 2 Y) := by
      congr 1
      funext i
      fin_cases i <;> rfl
    have h' := N.map_update_smul (vec3 (I := I) W v 0) 2 c Y
    have hc' : N (vec3 W v (c • Y)) = c * N (vec3 W v Y) := by
      calc
        N (vec3 W v (c • Y)) =
            N (Function.update (vec3 (I := I) W v 0) 2 (c • Y)) := h3
        _ = c • N (Function.update (vec3 (I := I) W v 0) 2 Y) := h'
        _ = c • N (vec3 W v Y) := congrArg (fun z => c • z) h4.symm
        _ = c * N (vec3 W v Y) := by rw [smul_eq_mul]
    rw [hc, hc']
    ring
  rw [hRm, hHess, hN1, hN2, hN3]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedIndexIntegrand_smul_self_of_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (f : Real → Real) (f' s : Real)
    (hf : DifferentiableAt Real f s) (hderiv : deriv f s = f')
    (hP : DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdaptedAt S T alpha P s) :
    lRegularizedIndexIntegrand S T alpha (fun r => f r • P r)
        (fun r => f r • P r) s =
      (f s) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s +
        (1 / 2 : Real) * f' ^ 2 *
          (S.metric (T - s ^ 2)).inner (alpha s) (P s) (P s) -
        2 * s * f s * f' *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
  let g := S.metric (T - s ^ 2)
  let A := ricciSharp (I := I) g (alpha s)
  have hDP' : covDerivAlong (I := I) g alpha P s = (-2 * s) • A (P s) := by
    simpa only [IsLAdaptedAt, g, A] using hDP
  have hDW0 : covDerivAlong (I := I) g alpha (fun r => f r • P r) s =
      (deriv f s) • P s + f s • covDerivAlong (I := I) g alpha P s :=
    ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g alpha f P s hf hP
  have hDW : covDerivAlong (I := I) g alpha (fun r => f r • P r) s =
      f' • P s + f s • covDerivAlong (I := I) g alpha P s := by
    rw [← hderiv]
    exact hDW0
  have hI : lRegularizedIndexIntegrand S T alpha (fun r => f r • P r)
        (fun r => f r • P r) s =
      (1 / 2 : Real) * (S.metric (T - s ^ 2)).inner (alpha s)
        (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha
          (fun r => f r • P r) s)
        (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha
          (fun r => f r • P r) s) +
      lIndexPotential S T alpha s ((fun r => f r • P r) s)
        ((fun r => f r • P r) s) := by
    simp only [lRegularizedIndexIntegrand, lIndexPotential]
    ring
  have hI0 : lRegularizedIndexIntegrand S T alpha P P s =
      (1 / 2 : Real) * (S.metric (T - s ^ 2)).inner (alpha s)
        (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha P s)
        (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha P s) +
      lIndexPotential S T alpha s (P s) (P s) := by
    simp only [lRegularizedIndexIntegrand, lIndexPotential]
    ring
  let G : TangentSpace I (alpha s) → TangentSpace I (alpha s) → Real :=
    fun x y => g.inner (alpha s) x y
  have hGadd : ∀ x y z : TangentSpace I (alpha s), G (x + y) z = G x z + G y z := by
    intro x y z
    change g.inner (alpha s) (x + y) z = g.inner (alpha s) x z + g.inner (alpha s) y z
    rw [map_add, add_apply]
  have hGsmul : ∀ (c : Real) (x y : TangentSpace I (alpha s)),
      G (c • x) y = c * G x y := by
    intro c x y
    change g.inner (alpha s) (c • x) y = c * g.inner (alpha s) x y
    rw [map_smul, smul_apply]
    rfl
  have hGsymm : ∀ x y : TangentSpace I (alpha s), G x y = G y x :=
    fun x y => g.symm (alpha s) x y
  have hcross : G ((A : TangentSpace I (alpha s) →ₗ[Real] TangentSpace I (alpha s)) (P s)) (P s) =
      S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
    change g.inner (alpha s) (A (P s)) (P s) = _
    rw [inner_ricciSharp, ← metricRicciAt_apply_eq_ricciTensor]
    rfl
  let B : TangentSpace I (alpha s) → TangentSpace I (alpha s) → Real :=
    fun Y W => lIndexPotential S T alpha s Y W
  have hB : ∀ (c : Real) (x y : TangentSpace I (alpha s)),
      B (c • x) (c • y) = c ^ 2 * B x y :=
    fun c x y => lIndexPotential_smul S T alpha s c x y
  have hmain := indexIntegrand_smul_self_bilin (F := TangentSpace I (alpha s))
    (G := G) hGadd hGsmul hGsymm
    (B := B) hB
    (A := (A : TangentSpace I (alpha s) →ₗ[Real] TangentSpace I (alpha s)))
    (P := P s) (DP := covDerivAlong (I := I) g alpha P s) s (f s) f' hDP'
  rw [hcross, ← hI0] at hmain
  rw [hI, hDW]
  exact hmain

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_smul_function_self_of_isLAdaptedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (f : Real → Real) (s : Real)
    (hf : DifferentiableAt Real f s)
    (hP : DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdaptedAt S T alpha P s) :
    lRegularizedIndexIntegrand S T alpha (fun r ↦ f r • P r)
        (fun r ↦ f r • P r) s =
      (f s) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s +
        (1 / 2 : Real) * (deriv f s) ^ 2 *
          (S.metric (T - s ^ 2)).inner (alpha s) (P s) (P s) -
        2 * s * f s * deriv f s *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
  exact lRegularizedIndexIntegrand_smul_self_of_hasDerivAt S T alpha P f (deriv f s) s
    hf rfl hP hDP

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_linear_cutoff_self_of_isLAdaptedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (b s : Real) (hb : b ≠ 0)
    (hP : DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdaptedAt S T alpha P s) :
    lRegularizedIndexIntegrand S T alpha (fun r ↦ (r / b) • P r)
        (fun r ↦ (r / b) • P r) s =
      (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s +
        (1 / (2 * b ^ 2)) *
          (S.metric (T - s ^ 2)).inner (alpha s) (P s) (P s) -
        (2 * s ^ 2 / b ^ 2) *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
  have hderiv : deriv (fun r : Real => r / b) s = 1 / b :=
    ((hasDerivAt_id s).div_const b).deriv
  have hf : DifferentiableAt Real (fun r : Real => r / b) s := by fun_prop
  have h := lRegularizedIndexIntegrand_smul_self_of_hasDerivAt S T alpha P
    (fun r : Real => r / b) (1 / b) s hf hderiv hP hDP
  rw [h]
  field_simp [hb]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndex_linear_cutoff_self_of_isLAdapted
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (b : Real) (hb : 0 < b)
    (ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hP : ∀ s ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdapted S T alpha P (Set.Icc (0 : Real) b))
    (hIint : IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s)
      MeasureTheory.volume 0 b)
    (hRint : IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / b ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)))
      MeasureTheory.volume 0 b) :
    lRegularizedIndex S T alpha (fun s ↦ (s / b) • P s)
        (fun s ↦ (s / b) • P s) 0 b =
      (1 / (2 * b)) *
          (S.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) +
        ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s -
            (2 * s ^ 2 / b ^ 2) *
              S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s))) := by
  let F : Real → Real := fun s ↦
    (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s
  let N : Real → Real := fun s ↦
    (1 / (2 * b ^ 2)) *
      (S.metric (T - s ^ 2)).inner (alpha s) (P s) (P s)
  let R : Real → Real := fun s ↦
    (2 * s ^ 2 / b ^ 2) *
      S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s))
  have hpt : ∀ s ∈ Set.uIcc (0 : Real) b,
      lRegularizedIndexIntegrand S T alpha (fun r ↦ (r / b) • P r)
          (fun r ↦ (r / b) • P r) s = F s + N s - R s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) b := by
      simpa only [Set.uIcc_of_le hb.le] using hs
    simpa only [F, N, R] using
      lRegularizedIndexIntegrand_linear_cutoff_self_of_isLAdaptedAt
        (I := I) S T alpha P b s hb.ne' (hP s hs') (hDP s hs')
  have hNconst : ∀ s ∈ Set.uIcc (0 : Real) b, N s = N b := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) b := by
      simpa only [Set.uIcc_of_le hb.le] using hs
    have hpair := metric_inner_eq_of_isLAdapted (I := I) S hS T alpha P P hs'.2
      (fun r hr ↦ ht r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ halpha r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
    dsimp only [N]
    rw [hpair]
  have hNint : IntervalIntegrable N MeasureTheory.volume 0 b := by
    rw [intervalIntegrable_congr (f := N) (g := fun _ : Real ↦ N b) (by
      intro s hs
      exact hNconst s (Set.uIoc_subset_uIcc hs))]
    exact intervalIntegrable_const
  have hNintegral :
      (∫ s in (0 : Real)..b, N s) =
        (1 / (2 * b)) *
          (S.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) := by
    calc
      (∫ s in (0 : Real)..b, N s) = ∫ _s in (0 : Real)..b, N b :=
        intervalIntegral.integral_congr hNconst
      _ = (1 / (2 * b)) *
          (S.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, N]
        field_simp [hb.ne']
  unfold lRegularizedIndex
  rw [intervalIntegral.integral_congr hpt]
  rw [intervalIntegral.integral_sub (hIint.add hNint) hRint,
    intervalIntegral.integral_add hIint hNint,
    intervalIntegral.integral_sub hIint hRint, hNintegral]
  ring

end DifferentialGeometry.RicciFlow.Perelman
