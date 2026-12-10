module

public import Mathlib.Data.Nat.Choose.Sum
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.IteratedCovariantDerivative
public import DifferentialGeometry.Geometry.Flow.CurveShortening.CalculusGeometry
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Connection

open DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}



omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem Field.smoothOn_iteratedDs
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJun : UniqueDiffOn ℝ J)
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) J) (m : ℕ) :
    CurveMap.Field.SmoothOn (I := I) (c.iteratedDs g m V) J := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    simp only [iteratedDs, Function.iterate_succ_apply']
    exact Field.smoothOn_Ds g hG hJ hJun c hc hi (c.iteratedDs g m V) ih

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem Ds_contMDiff (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V : c.Field (I := I)) (t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, c.Ds g V x t⟩ : TangentBundle I M)) := by
  have hs := (c.speed_contDiff g J hc hi t ht).inv (fun x => (c.speed_pos g hi x t ht).ne')
  exact hs.contMDiff.smul_bundle (Connection.ParallelTransport.contMDiff_covDerivAlong (g t) hV (m := ⊤) (by simp))

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem iteratedDs_contMDiff (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V : c.Field (I := I)) (t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M))) (m : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, c.iteratedDs g m V x t⟩ : TangentBundle I M)) := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    simp only [iteratedDs, Function.iterate_succ_apply']
    exact c.Ds_contMDiff g hc hi (c.iteratedDs g m V) t ht ih

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem iterated_ds_inner
    (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ}
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V W : c.Field (I := I)) (t : ℝ) (ht : t ∈ J)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun x => (⟨c.lift x t, W x t⟩ : TangentBundle I M)))
    (m : ℕ) (x : ℝ) :
    (c.ds g)^[m] (fun y τ => (g τ).inner (c.lift y τ) (V y τ) (W y τ)) x t =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (g t).inner (c.lift x t) (c.iteratedDs g i V x t) (c.iteratedDs g (m - i) W x t) := by
  have hds_iter (m : ℕ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
      (c.ds g)^[m] F x t =
        iteratedArcDeriv (fun y => c.speed g y t) m (fun y => F y t) x := by
    induction m generalizing F x with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        simp only [CurveMap.ds]
        rw [iteratedArcDeriv, Function.iterate_succ_apply']
        congr 2
        funext y
        exact ih F y
  have hDs_iter (m : ℕ) (V : c.Field (I := I)) (x t : ℝ) :
      c.iteratedDs g m V x t =
        iteratedCovDerivAlong (g t) (fun y => c.lift y t)
          (fun y => c.speed g y t) m (fun y => V y t) x := by
    induction m generalizing V x with
    | zero => rfl
    | succ m ih =>
        rw [CurveMap.iteratedDs, Function.iterate_succ_apply']
        simp only [CurveMap.Ds, CurveMap.Dx]
        rw [iteratedCovDerivAlong, Function.iterate_succ_apply']
        congr 2
        funext y
        simpa only [CurveMap.iteratedDs, iteratedCovDerivAlong] using ih V y
  have h := iterated_covDerivAlong_inner (g := g t) (c := fun y => c.lift y t)
    (V := fun y => V y t) (W := fun y => W y t) (σ := fun y => c.speed g y t)
    hV hW (c.speed_contDiff g J hc hi t ht)
    (fun y => (c.speed_pos g hi y t ht).ne') m x
  rw [hds_iter]
  simpa only [hDs_iter] using h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [I.Boundaryless] [T2Space M] in
theorem iterated_ds_contDiff (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (a : ℝ → ℝ → ℝ) (t : ℝ) (ht : t ∈ J) (ha : ContDiff ℝ ∞ (fun x => a x t)) (m : ℕ) :
    ContDiff ℝ ∞ (fun x => (c.ds g)^[m] a x t) := by
  have hs := (c.speed_contDiff g J hc hi t ht).inv (fun x => (c.speed_pos g hi x t ht).ne')
  induction m with
  | zero => exact ha
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change ContDiff ℝ ∞ (fun x => (c.speed g x t)⁻¹ * deriv (fun y => (c.ds g)^[m] a y t) x)
    exact hs.mul ih.deriv'

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem iteratedDs_smul
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (c : CurveMap M) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (a : ℝ → ℝ → ℝ) (V : c.Field (I := I)) (t : ℝ) (ht : t ∈ J)
    (ha : ContDiff ℝ ∞ (fun x => a x t))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M)))
    (m : ℕ) (x : ℝ) :
    c.iteratedDs g m (fun y τ => a y τ • V y τ) x t =
      ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * (c.ds g)^[i] a x t) •
        c.iteratedDs g (m - i) V x t := by
  have hds_iter (m : ℕ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
      (c.ds g)^[m] F x t =
        iteratedArcDeriv (fun y => c.speed g y t) m (fun y => F y t) x := by
    induction m generalizing F x with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        simp only [CurveMap.ds]
        rw [iteratedArcDeriv, Function.iterate_succ_apply']
        congr 2
        funext y
        exact ih F y
  have hDs_iter (m : ℕ) (V : c.Field (I := I)) (x t : ℝ) :
      c.iteratedDs g m V x t =
        iteratedCovDerivAlong (g t) (fun y => c.lift y t)
          (fun y => c.speed g y t) m (fun y => V y t) x := by
    induction m generalizing V x with
    | zero => rfl
    | succ m ih =>
        rw [CurveMap.iteratedDs, Function.iterate_succ_apply']
        simp only [CurveMap.Ds, CurveMap.Dx]
        rw [iteratedCovDerivAlong, Function.iterate_succ_apply']
        congr 2
        funext y
        simpa only [CurveMap.iteratedDs, iteratedCovDerivAlong] using ih V y
  have h := iterated_covDerivAlong_smul (g := g t) (c := fun y => c.lift y t)
    (a := fun y => a y t) (V := fun y => V y t) (σ := fun y => c.speed g y t)
    ha hV (c.speed_contDiff g J hc hi t ht)
    (fun y => (c.speed_pos g hi y t ht).ne') m x
  rw [hDs_iter]
  simpa only [hds_iter, hDs_iter] using h

omit [CompleteSpace E] [SigmaCompactSpace M] [I.Boundaryless] [T2Space M] in
theorem iteratedDs_unitTangent_succ (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (m : ℕ) :
    c.iteratedDs g (m + 1) (c.unitTangent g) = c.iteratedDs g m (c.curvatureVector g) := by
  simp only [CurveMap.iteratedDs, Function.iterate_succ_apply, CurveMap.curvatureVector]


end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
