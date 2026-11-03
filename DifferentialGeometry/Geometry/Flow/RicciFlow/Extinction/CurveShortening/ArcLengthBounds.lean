module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CurvatureDerivativeBounds
public import DifferentialGeometry.Geometry.Curve.ArcLengthBounds

@[expose] public section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_iteratedDs_unitTangent_bounds_of_curvature_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hi : c.ImmersedOn (I := I) J)
    (hbound : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.curvatureVector g)) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.unitTangent g)) x t) ≤ C := by
  intro m
  cases m with
  | zero =>
    refine ⟨1, fun x t ht => ?_⟩
    simp only [iteratedDs, Function.iterate_zero, id_eq, normSq,
      c.unitTangent_inner_self g hi x t ht, Real.sqrt_one, le_refl]
  | succ m =>
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨C, fun x t ht => ?_⟩
    rw [c.iteratedDs_unitTangent_succ g m]
    exact hC x t ht

variable [T2Space M] [I.Boundaryless]

theorem exists_iterated_ds_inner_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V W : c.Field (I := I))
    (hV : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M)))
    (hW : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, W x t⟩ : TangentBundle I M)))
    (hVB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m V) x t) ≤ C)
    (hWB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m W) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      |(c.ds g)^[m] (fun y τ => (g τ).inner (c.lift y τ) (V y τ) (W y τ)) x t| ≤ C := by
  have hds_iter : ∀ (m : ℕ) (f : ℝ → ℝ → ℝ) (x t : ℝ),
      (c.ds g)^[m] f x t =
        (DifferentialGeometry.Geometry.Curve.ds (g t) (fun y => c.lift y t))^[m]
          (fun y => f y t) x := by
    intro m
    induction m with
    | zero =>
      intro f x t
      rfl
    | succ m ih =>
      intro f x t
      simp only [Function.iterate_succ_apply']
      change (c.speed g x t)⁻¹ * deriv (fun y => (c.ds g)^[m] f y t) x =
        (DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c.lift y t) x)⁻¹ *
          deriv (fun y =>
            (DifferentialGeometry.Geometry.Curve.ds (g t) (fun z => c.lift z t))^[m]
              (fun z => f z t) y) x
      rw [funext (fun y => ih f y t)]
      rfl
  have hDs_slice : ∀ (W : c.Field (I := I)) (x t : ℝ),
      c.Ds g W x t =
        DifferentialGeometry.Geometry.Curve.Ds (g t) (fun y => c.lift y t)
          (fun y => W y t) x := by
    intro W x t
    rfl
  have hiter : ∀ (m : ℕ) (V : c.Field (I := I)) (x t : ℝ),
      c.iteratedDs g m V x t =
        DifferentialGeometry.Geometry.Curve.iteratedDs (g t) (fun y => c.lift y t) m
          (fun y => V y t) x := by
    intro m
    induction m with
    | zero =>
      intro V x t
      rfl
    | succ m ih =>
      intro V x t
      rw [CurveMap.iteratedDs]
      rw [DifferentialGeometry.Geometry.Curve.iteratedDs]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hDs_slice]
      rw [show (fun y => (c.Ds g)^[m] V y t) =
          (DifferentialGeometry.Geometry.Curve.Ds (g t) (fun y => c.lift y t))^[m]
            (fun y => V y t) from funext (fun y => ih V y t)]
  have hVB' : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (DifferentialGeometry.Geometry.Curve.normSq (g t) (fun y => c.lift y t)
        (DifferentialGeometry.Geometry.Curve.iteratedDs (g t) (fun y => c.lift y t) m
          (fun y => V y t)) x) ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hVB m
    refine ⟨C, fun x t ht => ?_⟩
    simpa only [hiter, CurveMap.normSq,
      DifferentialGeometry.Geometry.Curve.normSq] using hC x t ht
  have hWB' : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (DifferentialGeometry.Geometry.Curve.normSq (g t) (fun y => c.lift y t)
        (DifferentialGeometry.Geometry.Curve.iteratedDs (g t) (fun y => c.lift y t) m
          (fun y => W y t)) x) ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hWB m
    refine ⟨C, fun x t ht => ?_⟩
    simpa only [hiter, CurveMap.normSq,
      DifferentialGeometry.Geometry.Curve.normSq] using hC x t ht
  intro m
  obtain ⟨C, hC⟩ :=
    DifferentialGeometry.Geometry.Curve.exists_iterated_ds_inner_bounds
      g (fun x t => c.lift x t)
      (fun t ht => contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht))
      (fun t ht x => hi x t ht) V W hV hW hVB' hWB' m
  refine ⟨C, fun x t ht => ?_⟩
  have hC' : |(c.ds g)^[m]
      (fun y τ => (g τ).inner (c.lift y τ) (V y τ) (W y τ)) x t| ≤ C := by
    rw [hds_iter m (fun y τ => (g τ).inner (c.lift y τ) (V y τ) (W y τ)) x t]
    exact hC x t ht
  rw [c.iterated_ds_inner g hc hi V W t ht (hV t ht) (hW t ht) m x] at hC'
  rw [c.iterated_ds_inner g hc hi V W t ht (hV t ht) (hW t ht) m x]
  exact hC'

theorem exists_iterated_ds_curvatureSq_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (hbound : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.curvatureVector g)) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J → |(c.ds g)^[m] (c.curvatureSq g) x t| ≤ C := by
  exact c.exists_iterated_ds_inner_bounds g hc hi (c.curvatureVector g) (c.curvatureVector g)
    (fun t ht => c.curvatureVector_contMDiff g J hc hi t ht)
    (fun t ht => c.curvatureVector_contMDiff g J hc hi t ht) hbound hbound

variable [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      Real.sqrt (c.normSq B.family.metric
        (c.iteratedDs B.family.metric m (c.unitTangent B.family.metric)) x t) ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iteratedDs_unitTangent_bounds_of_curvature_bounds B.family.metric
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

theorem exists_iterated_ds_curvatureSq_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      |(c.ds B.family.metric)^[m] (c.curvatureSq B.family.metric) x t| ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iterated_ds_curvatureSq_bounds B.family.metric
    (hc.smooth.mono (prod_mono_right hsub))
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap
