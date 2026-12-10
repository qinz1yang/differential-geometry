module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Tactic.Ring
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.Parseval

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.OrthonormalFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem orthonormal_tangent_expansion
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (u : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E), g.inner x (e i) u • e i) = u := by
  classical
  have hfin : FiniteDimensional ℝ E :=
    FiniteDimensional.of_finrank_pos (NeZero.pos (Module.finrank ℝ E))
  let _ : FiniteDimensional ℝ (TangentSpace I x) := by
    change FiniteDimensional ℝ E
    exact hfin
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I x |
      RCLike.re (cd.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  have horth' : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hinner_eq]
    exact horth i j
  have h := DifferentialGeometry.Analysis.InnerProductSpace.orthonormal_expansion
    (V := TangentSpace I x) horth' u
  change (∑ i : Fin (Module.finrank ℝ E), g.inner x (e i) u • e i) = u at h
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [BoundarylessManifold I M] in
theorem parseval_family_inner_mul_sum
    (g : SmoothRiemannianMetric I M) (x : M)
    {N : ℕ} (W : Fin N → TangentSpace I x)
    (hW : ∀ u : TangentSpace I x, (∑ a : Fin N, g.inner x (W a) u • W a) = u)
    (u v : TangentSpace I x) :
    (∑ a : Fin N, g.inner x (W a) u * g.inner x (W a) v) = g.inner x u v := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I x |
      RCLike.re (cd.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  have hW' : ∀ u : TangentSpace I x,
      (∑ a : Fin N, inner ℝ (W a) u • W a) = u := by
    intro u
    simpa only [hinner_eq] using hW u
  simpa only [hinner_eq] using
    DifferentialGeometry.Analysis.InnerProductSpace.parseval_family_inner_mul_sum
      (V := TangentSpace I x) W hW' u v

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem parseval_family_sum_bilin_eq
    (g : SmoothRiemannianMetric I M) (x : M)
    {N : ℕ} (W : Fin N → TangentSpace I x)
    (hW : ∀ u : TangentSpace I x, (∑ a : Fin N, g.inner x (W a) u • W a) = u)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] Z) :
    (∑ a : Fin N, B (W a) (W a)) =
      ∑ i : Fin (Module.finrank ℝ E), B (e i) (e i) := by
  classical
  have hfin : FiniteDimensional ℝ E :=
    FiniteDimensional.of_finrank_pos (NeZero.pos (Module.finrank ℝ E))
  let _ : FiniteDimensional ℝ (TangentSpace I x) := by
    change FiniteDimensional ℝ E
    exact hfin
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {z : TangentSpace I x |
      RCLike.re (cd.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  have hW' : ∀ u : TangentSpace I x,
      (∑ a : Fin N, inner ℝ (W a) u • W a) = u := by
    intro u
    simpa only [hinner_eq] using hW u
  have horth' : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hinner_eq]
    exact horth i j
  exact DifferentialGeometry.Analysis.InnerProductSpace.parseval_family_sum_bilin_eq
    (V := TangentSpace I x) W hW' e horth' B


end DifferentialGeometry.Geometry.Metric.OrthonormalFrame

end
