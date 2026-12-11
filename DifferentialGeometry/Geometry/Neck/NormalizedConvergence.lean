module

public import DifferentialGeometry.Geometry.Neck.PrecisionMonotonicity
public import DifferentialGeometry.Topology.Exhaustion

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u
variable {M : ℕ → Type u} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (M n)]
  [∀ n, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (M n)]

theorem StaticCap.NormalizedNeck.metricCInfConvergenceOn_restrict_of_precision_tendsto_zero
    {g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M n)} {eps : ℕ → ℝ} {k : ℕ → ℕ}
    (N : ∀ n, NormalizedNeck (g n) (eps n) (k n))
    {δ : ℝ} (hprecision : ∀ n, eps n ≤ δ)
    (heps : Tendsto eps atTop (𝓝 0)) (hk : Tendsto k atTop atTop) :
    ∀ K : Set (neckBuffer δ), MetricCInfConvergenceOn K
      (fun n => (N n).normalizedMetric.restrictOpenOfSubset
        (neckBuffer_le_of_le (N n).delta_pos (hprecision n)))
      (roundCylinderMetric.restrictOpen (neckBuffer δ))
      (roundCylinderMetric.restrictOpen (neckBuffer δ)) := by
  have hδ : 0 < δ := (N 0).delta_pos.trans_le (hprecision 0)
  intro K p η hη
  have hsmall : ∀ᶠ n in atTop, eps n < min (η / 2) ((δ⁻¹ + 1)⁻¹) :=
    heps.eventually_lt_const (lt_min (by positivity) (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hsmall.and (hk.eventually_ge_atTop p))
  refine ⟨n₀, fun n hn => ?_⟩
  have hepsη : eps n < η / 2 := (hn₀ n hn).1.trans_le (min_le_left _ _)
  have hwidth : δ⁻¹ + 1 < (eps n)⁻¹ := by
    have hepswidth : eps n < (δ⁻¹ + 1)⁻¹ :=
      (hn₀ n hn).1.trans_le (min_le_right _ _)
    have hinv := (inv_lt_inv₀ (by positivity : 0 < (δ⁻¹ + 1)⁻¹)
      (N n).delta_pos).mpr hepswidth
    simpa only [inv_inv] using hinv
  have hreference : (roundCylinderMetric.restrictOpen (neckBuffer (eps n))).restrictOpenOfSubset
      (neckBuffer_le_of_le (N n).delta_pos (hprecision n)) =
      roundCylinderMetric.restrictOpen (neckBuffer δ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  have hpoint (a : ℕ) (ha : a ≤ p) (x : neckBuffer δ) :
      metricDerivNorm a
        ((N n).normalizedMetric.restrictOpenOfSubset
          (neckBuffer_le_of_le (N n).delta_pos (hprecision n)))
        (roundCylinderMetric.restrictOpen (neckBuffer δ))
        (roundCylinderMetric.restrictOpen (neckBuffer δ)) x ≤ η / 2 := by
    let : SigmaCompactSpace (neckBuffer (eps n)) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen NeckCylinderModel (neckBuffer (eps n)).isOpen)
    rw [← hreference, DerivativeNorm.Flat.metricDerivNorm_flat]
    apply le_trans (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (isCompact_neckClosedTest (eps n))
      (ha.trans (hn₀ n hn).2) _ _ _ ?_) (le_trans (N n).closeness.le hepsη.le)
    have hx := x.property
    change -(eps n)⁻¹ ≤ x.val.2 ∧ x.val.2 ≤ (eps n)⁻¹
    change -δ⁻¹ - 1 < x.val.2 ∧ x.val.2 < δ⁻¹ + 1 at hx
    constructor <;> linarith
  exact lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall K p _ _ _
    (η / 2) (by positivity) (fun a ha x _ => hpoint a ha x)) (by linarith)

theorem iUnion_neckBuffer_eq_univ_of_tendsto_zero
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    (⋃ n, (StaticCap.neckBuffer (δ n) : Set StaticCap.NeckCylinder)) = univ := by
  apply eq_univ_of_forall
  intro x
  have ha : 0 < (|x.2| + 1)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const ha).exists
  have hw : |x.2| + 1 < (δ n)⁻¹ := by
    simpa only [inv_inv] using
      (inv_lt_inv₀ ha (hδ n)).mpr hn
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  change -(δ n)⁻¹ - 1 < x.2 ∧ x.2 < (δ n)⁻¹ + 1
  constructor <;> linarith [le_abs_self x.2, neg_le_abs x.2]

theorem exhaustsByOpen_neckBuffer_of_antitone_tendsto_zero
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hanti : Antitone δ)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (StaticCap.neckBuffer (δ n) : Set StaticCap.NeckCylinder)) := by
  have hmono : Monotone (fun n => (StaticCap.neckBuffer (δ n) : Set StaticCap.NeckCylinder)) := by
    intro n m hnm
    exact neckBuffer_le_of_le (hδ m) (hanti hnm)
  refine ⟨fun n => (StaticCap.neckBuffer (δ n)).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
  intro K hK
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (StaticCap.neckBuffer (δ n) : Set StaticCap.NeckCylinder))
    (fun n => (StaticCap.neckBuffer (δ n)).isOpen) (by
      rw [iUnion_neckBuffer_eq_univ_of_tendsto_zero hδ hlim]
      exact subset_univ _) (fun n m => ⟨max n m, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
  exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩

end DifferentialGeometry.Geometry.Neck
