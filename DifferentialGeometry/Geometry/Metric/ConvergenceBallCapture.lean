import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem eventually_ball_subset_image_closedBall_of_tendsto_quadratic_form
    {L : SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric I M}
    {f : N → M} (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    {p : N} {s rho R : ℝ}
    (hrho : 0 < rho) (hrhoR : rho < R)
    (hcompact : IsCompact (riemannianClosedBallOf L p R))
    (hconv : ∀ eps > 0, ∀ᶠ t in 𝓝[<] s,
      ∀ y ∈ riemannianClosedBallOf L p R, ∀ v : TangentSpace I y,
        L.inner y v v ≤ (1 + eps) * (g t).inner (f y)
          (mfderiv I I f y v) (mfderiv I I f y v)) :
    ∀ᶠ t in 𝓝[<] s,
      riemannianBallOf (g t) (f p) rho ⊆ f '' riemannianClosedBallOf L p R := by
  let B : ℝ := R / rho
  have hB : 1 < B := (lt_div_iff₀ hrho).mpr (by simpa only [one_mul] using hrhoR)
  have hB0 : 0 < B := zero_lt_one.trans hB
  have heps : 0 < B ^ 2 - 1 := by nlinarith
  have hlow : ∀ᶠ t in 𝓝[<] s,
      ∀ y ∈ riemannianClosedBallOf L p R, ∀ v : TangentSpace I y,
        L.inner y v v ≤ B ^ 2 * (g t).inner (f y)
          (mfderiv I I f y v) (mfderiv I I f y v) := by
    filter_upwards [hconv (B ^ 2 - 1) heps] with t ht
    intro y hy v
    convert ht y hy v using 2
    ring
  have hradius : R / B = rho := by
    dsimp only [B]
    field_simp [ne_of_gt (hrho.trans hrhoR)]
  filter_upwards [hlow] with t ht
  let f' : (⊤ : TopologicalSpace.Opens N) → M := fun x => f x.val
  have hf' : IsLocalDiffeomorph I I ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_comp hf
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := I) ⊤)
  have hcap := ball_subset_image_of_metric_lower_on_opens
    (g := g t) (h := L) (U := ⊤) (f := f') hf'
    (fun x y hxy => Subtype.ext (hinj hxy))
    ⟨p, trivial⟩ (R := R) (L := B) (hrho.trans hrhoR) hB0
    hcompact (by simp) (fun x hx v => by
      have hder : mfderiv I I f' x v = mfderiv I I f x.val v := by
        change mfderiv I I (f ∘ (Subtype.val : (⊤ : TopologicalSpace.Opens N) → N)) x v = _
        rw [mfderiv_comp_apply (x := x)
          (f := (Subtype.val : (⊤ : TopologicalSpace.Opens N) → N)) (g := f)
          (hf.mdifferentiable (by simp) x.val)
          (((contMDiff_subtype_val (I := I) (U := ⊤)).contMDiffAt).mdifferentiableAt
            (by simp : (∞ : WithTop ℕ∞) ≠ 0)) v,
          DifferentialGeometry.mfderiv_subtype_val_apply]
      change L.inner x.val v v ≤ B ^ 2 * (g t).inner (f' x)
        (mfderiv I I f' x v) (mfderiv I I f' x v)
      rw [hder]
      exact ht x.val hx v)
  rw [hradius] at hcap
  have himage : f' '' {x : (⊤ : TopologicalSpace.Opens N) |
      x.val ∈ riemannianClosedBallOf L p R} =
      f '' riemannianClosedBallOf L p R := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, trivial⟩, hy, rfl⟩
  rw [himage] at hcap
  simpa only [f'] using hcap

end DifferentialGeometry.Geometry.Metric

end
