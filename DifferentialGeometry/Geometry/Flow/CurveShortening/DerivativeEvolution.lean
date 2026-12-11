module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.TensorDerivatives

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]



theorem ds_ricci_eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (V W : c.Field (I := I)) (x t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => V y t) x) x)
    (hW : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => W y t) x) x) :
    c.ds G.metric (fun y τ => G.ricciAt τ (c.lift y τ) (vec2 (V y τ) (W y τ))) x t =
      nablaRicci G t (c.lift x t) (c.unitTangent G.metric x t) (V x t) (W x t) +
      G.ricciAt t (c.lift x t) (vec2 (c.Ds G.metric V x t) (W x t)) +
      G.ricciAt t (c.lift x t) (vec2 (V x t) (c.Ds G.metric W x t)) := by
  have hh := c.ds_tensor_eval G.metric G.ricci ![V, W] x t hγ (by
    intro i
    fin_cases i
    · exact hV
    · exact hW)
  have hv (y τ : ℝ) : (fun i => ![V, W] i y τ) = vec2 (V y τ) (W y τ) := by
    funext i; fin_cases i <;> rfl
  simp only [hv, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hh
  have h0 : Function.update (vec2 (V x t) (W x t)) 0 (c.Ds G.metric V x t) =
      vec2 (c.Ds G.metric V x t) (W x t) := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update (vec2 (V x t) (W x t)) 1 (c.Ds G.metric W x t) =
      vec2 (V x t) (c.Ds G.metric W x t) := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1] at hh
  simpa only [nablaRicci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, add_assoc] using hh

theorem ds_nablaRicci_eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U V W : c.Field (I := I)) (x t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x)
    (hU : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => U y t) x) x)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => V y t) x) x)
    (hW : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => W y t) x) x) :
    c.ds G.metric (fun y τ => nablaRicci G τ (c.lift y τ) (U y τ) (V y τ) (W y τ)) x t =
      totalNabla0SFun 3 (G.connection t) (covStep (G.metric t) 2 (G.ricci t)) (c.lift x t)
        (Fin.cons (c.unitTangent G.metric x t) (vec3 (U x t) (V x t) (W x t))) +
      nablaRicci G t (c.lift x t) (c.Ds G.metric U x t) (V x t) (W x t) +
      nablaRicci G t (c.lift x t) (U x t) (c.Ds G.metric V x t) (W x t) +
      nablaRicci G t (c.lift x t) (U x t) (V x t) (c.Ds G.metric W x t) := by
  have hh := c.ds_tensor_eval (r := 3) G.metric (fun τ => covStep (G.metric τ) 2 (G.ricci τ))
    ![U, V, W] x t hγ (by
      intro i
      fin_cases i
      · exact hU
      · exact hV
      · exact hW)
  have hv (y τ : ℝ) : (fun i => ![U, V, W] i y τ) = Fin.cons (U y τ) (vec2 (V y τ) (W y τ)) := by
    funext i; fin_cases i <;> rfl
  simp only [hv, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hh
  have h0 : Function.update (Fin.cons (α := fun _ : Fin 3 => TangentSpace I (c.lift x t)) (U x t) (vec2 (V x t) (W x t))) 0 (c.Ds G.metric U x t) =
      Fin.cons (c.Ds G.metric U x t) (vec2 (V x t) (W x t)) := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update (Fin.cons (α := fun _ : Fin 3 => TangentSpace I (c.lift x t)) (U x t) (vec2 (V x t) (W x t))) 1 (c.Ds G.metric V x t) =
      Fin.cons (U x t) (vec2 (c.Ds G.metric V x t) (W x t)) := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update (Fin.cons (α := fun _ : Fin 3 => TangentSpace I (c.lift x t)) (U x t) (vec2 (V x t) (W x t))) 2 (c.Ds G.metric W x t) =
      Fin.cons (U x t) (vec2 (V x t) (c.Ds G.metric W x t)) := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at hh
  have hvec : vec3 (U x t) (V x t) (W x t) = Fin.cons (U x t) (vec2 (V x t) (W x t)) := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  change c.ds G.metric (fun y τ => nablaRicci G τ (c.lift y τ) (U y τ) (V y τ) (W y τ)) x t =
    totalNabla0SFun 3 (G.connection t) (covStep (G.metric t) 2 (G.ricci t)) (c.lift x t)
      (Fin.cons (c.unitTangent G.metric x t) (Fin.cons (U x t) (vec2 (V x t) (W x t)))) +
    (nablaRicci G t (c.lift x t) (c.Ds G.metric U x t) (V x t) (W x t) +
      nablaRicci G t (c.lift x t) (U x t) (c.Ds G.metric V x t) (W x t) +
      nablaRicci G t (c.lift x t) (U x t) (V x t) (c.Ds G.metric W x t)) at hh
  exact hh.trans (by ring)

theorem ds_riemannCurvature_eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U V W Z : c.Field (I := I)) (x t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x)
    (hU : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => U y t) x) x)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => V y t) x) x)
    (hW : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => W y t) x) x)
    (hZ : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t) (fun y => Z y t) x) x) :
    c.ds G.metric (fun y τ => G.rm04At τ (c.lift y τ) (vec4 (U y τ) (V y τ) (W y τ) (Z y τ))) x t =
      totalNabla0SFun 4 (G.connection t) (G.rm04 t) (c.lift x t)
        (Fin.cons (c.unitTangent G.metric x t) (vec4 (U x t) (V x t) (W x t) (Z x t))) +
      G.rm04At t (c.lift x t) (vec4 (c.Ds G.metric U x t) (V x t) (W x t) (Z x t)) +
      G.rm04At t (c.lift x t) (vec4 (U x t) (c.Ds G.metric V x t) (W x t) (Z x t)) +
      G.rm04At t (c.lift x t) (vec4 (U x t) (V x t) (c.Ds G.metric W x t) (Z x t)) +
      G.rm04At t (c.lift x t) (vec4 (U x t) (V x t) (W x t) (c.Ds G.metric Z x t)) := by
  have hh := c.ds_tensor_eval G.metric G.rm04
    (fun i y τ => vec4 (U y τ) (V y τ) (W y τ) (Z y τ) i) x t hγ (by
      intro i
      fin_cases i
      · exact hU
      · exact hV
      · exact hW
      · exact hZ)
  rw [Fin.sum_univ_four] at hh
  have h0 : Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 0 (c.Ds G.metric U x t) =
      vec4 (c.Ds G.metric U x t) (V x t) (W x t) (Z x t) := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 1 (c.Ds G.metric V x t) =
      vec4 (U x t) (c.Ds G.metric V x t) (W x t) (Z x t) := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 2 (c.Ds G.metric W x t) =
      vec4 (U x t) (V x t) (c.Ds G.metric W x t) (Z x t) := by
    funext i; fin_cases i <;> rfl
  have h3 : Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 3 (c.Ds G.metric Z x t) =
      vec4 (U x t) (V x t) (W x t) (c.Ds G.metric Z x t) := by
    funext i; fin_cases i <;> rfl
  change c.ds G.metric (fun y τ => G.rm04At τ (c.lift y τ) (vec4 (U y τ) (V y τ) (W y τ) (Z y τ))) x t =
    totalNabla0SFun 4 (G.connection t) (G.rm04 t) (c.lift x t)
      (Fin.cons (c.unitTangent G.metric x t) (vec4 (U x t) (V x t) (W x t) (Z x t))) +
    (G.rm04At t (c.lift x t) (Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 0 (c.Ds G.metric U x t)) +
    G.rm04At t (c.lift x t) (Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 1 (c.Ds G.metric V x t)) +
    G.rm04At t (c.lift x t) (Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 2 (c.Ds G.metric W x t)) +
    G.rm04At t (c.lift x t) (Function.update (vec4 (U x t) (V x t) (W x t) (Z x t)) 3 (c.Ds G.metric Z x t))) at hh
  rw [h0, h1, h2, h3] at hh
  exact hh.trans (by ring)

omit [I.Boundaryless] in
theorem contDiffAt_riemannCurvature_eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U V W Z : c.Field (I := I)) (x t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) x)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, U y t⟩ : TangentBundle I M)) x)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, V y t⟩ : TangentBundle I M)) x)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, W y t⟩ : TangentBundle I M)) x)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, Z y t⟩ : TangentBundle I M)) x) :
    ContDiffAt ℝ ∞ (fun y => G.rm04At t (c.lift y t) (vec4 (U y t) (V y t) (W y t) (Z y t))) x :=
  c.contDiffAt_tensor_eval (G.rm04 t) (fun i y τ => vec4 (U y τ) (V y τ) (W y τ) (Z y τ) i)
    x t hγ (by
      intro i
      fin_cases i
      · exact hU
      · exact hV
      · exact hW
      · exact hZ)

omit [I.Boundaryless] in
theorem contDiffAt_nablaRicci_eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U V W : c.Field (I := I)) (x t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) x)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, U y t⟩ : TangentBundle I M)) x)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, V y t⟩ : TangentBundle I M)) x)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, W y t⟩ : TangentBundle I M)) x) :
    ContDiffAt ℝ ∞ (fun y => nablaRicci G t (c.lift y t) (U y t) (V y t) (W y t)) x :=
  c.contDiffAt_tensor_eval (r := 3) (covStep (G.metric t) 2 (G.ricci t))
    (fun i y τ => Fin.cons (α := fun _ : Fin 3 => TangentSpace I (c.lift y τ)) (U y τ) (vec2 (V y τ) (W y τ)) i)
    x t hγ (by
      intro i
      fin_cases i
      · exact hU
      · exact hV
      · exact hW)

variable [CompleteSpace E] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem ds_ricciTangent (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.ds G.metric (c.ricciTangent G) x t =
      nablaRicci G t (c.lift x t) (c.unitTangent G.metric x t)
        (c.unitTangent G.metric x t) (c.unitTangent G.metric x t) +
      G.ricciAt t (c.lift x t) (vec2 (c.curvatureVector G.metric x t) (c.unitTangent G.metric x t)) +
      G.ricciAt t (c.lift x t) (vec2 (c.unitTangent G.metric x t) (c.curvatureVector G.metric x t)) := by
  have hγ := (contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)).mdifferentiable (by simp) x
  have hT := ParallelTransport.Derivative.chartRep_diff _ _ (c.unitTangent_contMDiff G.metric J hc hi t ht) x
  exact c.ds_ricci_eval G (c.unitTangent G.metric) (c.unitTangent G.metric) x t hγ hT hT

omit [SigmaCompactSpace M] in
theorem ds_ds_ricciTangent (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    let T := c.unitTangent G.metric
    let Hc := c.curvatureVector G.metric
    let V := c.Ds G.metric Hc
    c.ds G.metric (c.ds G.metric (c.ricciTangent G)) x t =
      totalNabla0SFun 3 (G.connection t) (covStep (G.metric t) 2 (G.ricci t)) (c.lift x t)
        (Fin.cons (T x t) (vec3 (T x t) (T x t) (T x t))) +
      nablaRicci G t (c.lift x t) (Hc x t) (T x t) (T x t) +
      2 * nablaRicci G t (c.lift x t) (T x t) (Hc x t) (T x t) +
      2 * nablaRicci G t (c.lift x t) (T x t) (T x t) (Hc x t) +
      G.ricciAt t (c.lift x t) (vec2 (V x t) (T x t)) +
      G.ricciAt t (c.lift x t) (vec2 (T x t) (V x t)) +
      2 * G.ricciAt t (c.lift x t) (vec2 (Hc x t) (Hc x t)) := by
  let T := c.unitTangent G.metric
  let Hc := c.curvatureVector G.metric
  let V := c.Ds G.metric Hc
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) :=
    contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  have hH := c.curvatureVector_contMDiff G.metric J hc hi t ht
  have hTr := ParallelTransport.Derivative.chartRep_diff _ _ hT x
  have hHr := ParallelTransport.Derivative.chartRep_diff _ _ hH x
  have hN : DifferentiableAt ℝ
      (fun y => nablaRicci G t (c.lift y t) (T y t) (T y t) (T y t)) x :=
    (c.contDiffAt_nablaRicci_eval G T T T x t (hγ x) (hT x) (hT x) (hT x)).differentiableAt (by simp)
  have hHT : DifferentiableAt ℝ
      (fun y => G.ricciAt t (c.lift y t) (vec2 (Hc y t) (T y t))) x :=
    (contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc Hc T x t ht hH hT)).differentiableAt (by simp)
  have hTH : DifferentiableAt ℝ
      (fun y => G.ricciAt t (c.lift y t) (vec2 (T y t) (Hc y t))) x :=
    (contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc T Hc x t ht hT hH)).differentiableAt (by simp)
  have hNH : DifferentiableAt ℝ (fun y => nablaRicci G t (c.lift y t) (T y t) (T y t) (T y t) +
      G.ricciAt t (c.lift y t) (vec2 (Hc y t) (T y t))) x := hN.add hHT
  have hfun : (fun y => c.ds G.metric (c.ricciTangent G) y t) =
      fun y => nablaRicci G t (c.lift y t) (T y t) (T y t) (T y t) +
        G.ricciAt t (c.lift y t) (vec2 (Hc y t) (T y t)) +
        G.ricciAt t (c.lift y t) (vec2 (T y t) (Hc y t)) :=
    funext (fun y => c.ds_ricciTangent G hc hi y t ht)
  have hsplit : c.ds G.metric (c.ds G.metric (c.ricciTangent G)) x t =
      c.ds G.metric (fun y τ => nablaRicci G τ (c.lift y τ) (T y τ) (T y τ) (T y τ)) x t +
      c.ds G.metric (fun y τ => G.ricciAt τ (c.lift y τ) (vec2 (Hc y τ) (T y τ))) x t +
      c.ds G.metric (fun y τ => G.ricciAt τ (c.lift y τ) (vec2 (T y τ) (Hc y τ))) x t := by
    change (c.speed G.metric x t)⁻¹ * deriv (fun y => c.ds G.metric (c.ricciTangent G) y t) x = _
    rw [hfun, deriv_fun_add hNH hTH, deriv_fun_add hN hHT]
    dsimp only [CurveMap.ds]
    ring
  rw [hsplit, c.ds_nablaRicci_eval G T T T x t ((hγ x).mdifferentiableAt (by simp)) hTr hTr hTr,
    c.ds_ricci_eval G Hc T x t ((hγ x).mdifferentiableAt (by simp)) hHr hTr,
    c.ds_ricci_eval G T Hc x t ((hγ x).mdifferentiableAt (by simp)) hTr hHr]
  change _ + (_ + _ + _) + (_ + _ + _) = _
  dsimp only [T, Hc, V, CurveMap.curvatureVector]
  ring

theorem inner_Ds_Ds_curvatureVector_unitTangent
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    (g t).inner (c.lift x t) (c.Ds g (c.Ds g (c.curvatureVector g)) x t) (c.unitTangent g x t) =
      -3 * (g t).inner (c.lift x t) (c.Ds g (c.curvatureVector g) x t) (c.curvatureVector g x t) := by
  have hH := c.curvatureVector_contMDiff g J hc hi t ht
  have hT := c.unitTangent_contMDiff g J hc hi t ht
  have hD : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c.lift y t, c.Ds g (c.curvatureVector g) y t⟩ : TangentBundle I M)) := by
    have hs := (c.speed_contDiff g J hc hi t ht).inv (fun y => (c.speed_pos g hi y t ht).ne')
    exact hs.contMDiff.smul_bundle (fun y =>
      ParallelTransport.Derivative.contMDiffAt_covDerivAlong (g t) (m := ⊤) (n := ⊤) (by simp) (hH y))
  have hh := c.ds_inner g J hc (c.Ds g (c.curvatureVector g)) (c.unitTangent g) x t ht hD hT
  have heq : (fun y => (g t).inner (c.lift y t) (c.Ds g (c.curvatureVector g) y t)
      (c.unitTangent g y t)) = fun y => -c.curvatureSq g y t :=
    funext (fun y => (tangent_curvature_geometry g c J hc hi y t ht).2.2)
  have hleft : c.ds g (fun y τ => (g τ).inner (c.lift y τ) (c.Ds g (c.curvatureVector g) y τ)
      (c.unitTangent g y τ)) x t = -c.ds g (c.curvatureSq g) x t := by
    dsimp only [CurveMap.ds]
    rw [heq, deriv.fun_neg, mul_neg]
  rw [hleft, c.ds_curvatureSq_eq g J hc hi x t ht] at hh
  change - (2 * (g t).inner (c.lift x t) (c.Ds g (c.curvatureVector g) x t)
      (c.curvatureVector g x t)) =
    (g t).inner (c.lift x t) (c.Ds g (c.Ds g (c.curvatureVector g)) x t) (c.unitTangent g x t) +
    (g t).inner (c.lift x t) (c.Ds g (c.curvatureVector g) x t) (c.curvatureVector g x t) at hh
  linarith

omit [SigmaCompactSpace M] in
theorem ds_curvature_forcing_pairing (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (Z : c.Field (I := I)) (x t : ℝ) (ht : t ∈ J)
    (hZ : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c.lift y t, Z y t⟩ : TangentBundle I M))) :
    let T := c.unitTangent G.metric
    let Hc := c.curvatureVector G.metric
    let V := c.Ds G.metric Hc
    let S : c.Field (I := I) → ℝ → ℝ → ℝ := fun U y τ =>
      G.rm04At τ (c.lift y τ) (vec4 (Hc y τ) (T y τ) (T y τ) (U y τ)) -
      2 * nablaRicci G τ (c.lift y τ) (T y τ) (T y τ) (U y τ) +
      nablaRicci G τ (c.lift y τ) (U y τ) (T y τ) (T y τ)
    c.ds G.metric (S Z) x t - S (c.Ds G.metric Z) x t =
      totalNabla0SFun 4 (G.connection t) (G.rm04 t) (c.lift x t)
        (Fin.cons (T x t) (vec4 (Hc x t) (T x t) (T x t) (Z x t))) +
      G.rm04At t (c.lift x t) (vec4 (V x t) (T x t) (T x t) (Z x t)) +
      G.rm04At t (c.lift x t) (vec4 (Hc x t) (Hc x t) (T x t) (Z x t)) +
      G.rm04At t (c.lift x t) (vec4 (Hc x t) (T x t) (Hc x t) (Z x t)) -
      2 * totalNabla0SFun 3 (G.connection t) (covStep (G.metric t) 2 (G.ricci t)) (c.lift x t)
        (Fin.cons (T x t) (vec3 (T x t) (T x t) (Z x t))) +
      totalNabla0SFun 3 (G.connection t) (covStep (G.metric t) 2 (G.ricci t)) (c.lift x t)
        (Fin.cons (T x t) (vec3 (Z x t) (T x t) (T x t))) -
      2 * nablaRicci G t (c.lift x t) (Hc x t) (T x t) (Z x t) -
      2 * nablaRicci G t (c.lift x t) (T x t) (Hc x t) (Z x t) +
      nablaRicci G t (c.lift x t) (Z x t) (Hc x t) (T x t) +
      nablaRicci G t (c.lift x t) (Z x t) (T x t) (Hc x t) := by
  let T := c.unitTangent G.metric
  let Hc := c.curvatureVector G.metric
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) :=
    contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  have hH := c.curvatureVector_contMDiff G.metric J hc hi t ht
  have hTr := ParallelTransport.Derivative.chartRep_diff _ _ hT x
  have hHr := ParallelTransport.Derivative.chartRep_diff _ _ hH x
  have hZr := ParallelTransport.Derivative.chartRep_diff _ _ hZ x
  have hR : DifferentiableAt ℝ
      (fun y => G.rm04At t (c.lift y t) (vec4 (Hc y t) (T y t) (T y t) (Z y t))) x :=
    (c.contDiffAt_riemannCurvature_eval G Hc T T Z x t (hγ x) (hH x) (hT x) (hT x) (hZ x)).differentiableAt (by simp)
  have hN : DifferentiableAt ℝ
      (fun y => nablaRicci G t (c.lift y t) (T y t) (T y t) (Z y t)) x :=
    (c.contDiffAt_nablaRicci_eval G T T Z x t (hγ x) (hT x) (hT x) (hZ x)).differentiableAt (by simp)
  have hN' : DifferentiableAt ℝ
      (fun y => nablaRicci G t (c.lift y t) (Z y t) (T y t) (T y t)) x :=
    (c.contDiffAt_nablaRicci_eval G Z T T x t (hγ x) (hZ x) (hT x) (hT x)).differentiableAt (by simp)
  have h2N : DifferentiableAt ℝ
      (fun y => 2 * nablaRicci G t (c.lift y t) (T y t) (T y t) (Z y t)) x := hN.const_mul 2
  have hRN : DifferentiableAt ℝ
      (fun y => G.rm04At t (c.lift y t) (vec4 (Hc y t) (T y t) (T y t) (Z y t)) -
        2 * nablaRicci G t (c.lift y t) (T y t) (T y t) (Z y t)) x := hR.sub h2N
  have hsplit :
      c.ds G.metric (fun y τ => G.rm04At τ (c.lift y τ) (vec4 (Hc y τ) (T y τ) (T y τ) (Z y τ)) -
        2 * nablaRicci G τ (c.lift y τ) (T y τ) (T y τ) (Z y τ) +
        nablaRicci G τ (c.lift y τ) (Z y τ) (T y τ) (T y τ)) x t =
      c.ds G.metric (fun y τ => G.rm04At τ (c.lift y τ) (vec4 (Hc y τ) (T y τ) (T y τ) (Z y τ))) x t -
      2 * c.ds G.metric (fun y τ => nablaRicci G τ (c.lift y τ) (T y τ) (T y τ) (Z y τ)) x t +
      c.ds G.metric (fun y τ => nablaRicci G τ (c.lift y τ) (Z y τ) (T y τ) (T y τ)) x t := by
    dsimp only [CurveMap.ds]
    rw [deriv_fun_add hRN hN', deriv_fun_sub hR h2N, deriv_const_mul 2 hN]
    ring
  dsimp only
  rw [hsplit, c.ds_riemannCurvature_eval G Hc T T Z x t ((hγ x).mdifferentiableAt (by simp)) hHr hTr hTr hZr,
    c.ds_nablaRicci_eval G T T Z x t ((hγ x).mdifferentiableAt (by simp)) hTr hTr hZr,
    c.ds_nablaRicci_eval G Z T T x t ((hγ x).mdifferentiableAt (by simp)) hZr hTr hTr]
  change _ = _
  dsimp only [T, Hc, CurveMap.curvatureVector]
  ring

omit [SigmaCompactSpace M] in
theorem ds_q (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.ds G.metric (c.q G) x t =
      2 * (G.metric t).inner (c.lift x t) (c.Ds G.metric (c.curvatureVector G.metric) x t)
        (c.curvatureVector G.metric x t) + c.ds G.metric (c.ricciTangent G) x t := by
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  have hk := (c.curvatureSq_contDiff G.metric J hc hi t ht).differentiable (by simp) x
  have hρ := (contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc
    (c.unitTangent G.metric) (c.unitTangent G.metric) x t ht hT hT)).differentiableAt (by simp)
  change c.ds G.metric (fun y τ => c.curvatureSq G.metric y τ + c.ricciTangent G y τ) x t = _
  rw [c.ds_add G.metric _ _ x t hk hρ, c.ds_curvatureSq_eq G.metric J hc hi x t ht]

omit [SigmaCompactSpace M] in
theorem ds_ds_q (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    c.ds G.metric (c.ds G.metric (c.q G)) x t =
      2 * (G.metric t).inner (c.lift x t) (c.Ds G.metric (c.Ds G.metric (c.curvatureVector G.metric)) x t)
        (c.curvatureVector G.metric x t) + 2 * c.normSq G.metric (c.Ds G.metric (c.curvatureVector G.metric)) x t +
      c.ds G.metric (c.ds G.metric (c.ricciTangent G)) x t := by
  let T := c.unitTangent G.metric
  let Hc := c.curvatureVector G.metric
  let V := c.Ds G.metric Hc
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  have hH := c.curvatureVector_contMDiff G.metric J hc hi t ht
  have hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, V y t⟩ : TangentBundle I M)) := by
    have hs := (c.speed_contDiff G.metric J hc hi t ht).inv (fun y => (c.speed_pos G.metric hi y t ht).ne')
    exact hs.contMDiff.smul_bundle (fun y =>
      ParallelTransport.Derivative.contMDiffAt_covDerivAlong (G.metric t) (m := ⊤) (n := ⊤) (by simp) (hH y))
  have hpair := c.differentiableAt_inner_slice G.metric J hc V Hc x t ht hV hH
  have h2pair : DifferentiableAt ℝ
      (fun y => 2 * (G.metric t).inner (c.lift y t) (V y t) (Hc y t)) x := hpair.const_mul 2
  have hρ : ContDiffAt ℝ ∞ (fun y => c.ricciTangent G y t) x :=
    contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc T T x t ht hT hT)
  have hdρ : DifferentiableAt ℝ (fun y => c.ds G.metric (c.ricciTangent G) y t) x :=
    (((c.speed_contDiff G.metric J hc hi t ht).contDiffAt.inv (c.speed_pos G.metric hi x t ht).ne').mul
      (hρ.derivWithin (m := ∞) (by simp))).differentiableAt (by simp)
  have heq : (fun y => c.ds G.metric (c.q G) y t) =
      fun y => 2 * (G.metric t).inner (c.lift y t) (V y t) (Hc y t) +
        c.ds G.metric (c.ricciTangent G) y t := funext (fun y => c.ds_q G hc hi y t ht)
  have hsplit : c.ds G.metric (c.ds G.metric (c.q G)) x t =
      2 * c.ds G.metric (fun y τ => (G.metric τ).inner (c.lift y τ) (V y τ) (Hc y τ)) x t +
      c.ds G.metric (c.ds G.metric (c.ricciTangent G)) x t := by
    change (c.speed G.metric x t)⁻¹ * deriv (fun y => c.ds G.metric (c.q G) y t) x = _
    rw [heq, deriv_fun_add h2pair hdρ, deriv_const_mul 2 hpair]
    dsimp only [CurveMap.ds]
    ring
  rw [hsplit, c.ds_inner G.metric J hc V Hc x t ht hV hH]
  change 2 * (_ + c.normSq G.metric V x t) + _ = _
  ring

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}


end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
