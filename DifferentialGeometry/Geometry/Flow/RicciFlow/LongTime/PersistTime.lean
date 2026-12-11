module

public import DifferentialGeometry.Geometry.Metric.Family.MetricFamilyContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabSpatialJets
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.EventData
open DifferentialGeometry.Geometry.Metric.Convergence
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def normFamily (Q : OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (t : ℝ) : Q.Metric :=
  if h : 0 < t then scaleMetric t⁻¹ (inv_pos.mpr h) (G t) else G t

theorem normFamily_of_pos (Q : OrientedThreeStage.{u}) (G : ℝ → Q.Metric) {t : ℝ}
    (ht : 0 < t) : normFamily Q G t = scaleMetric t⁻¹ (inv_pos.mpr ht) (G t) := by
  simp [normFamily, ht]

theorem metricSmoothUpTo_normFamily (Q : OrientedThreeStage.{u}) (G : ℝ → Q.Metric)
    {a b : ℝ} (ha : 0 < a) (hG : Q.MetricSmoothUpTo G (Icc a b)) :
    Q.MetricSmoothUpTo (normFamily Q G) (Icc a b) := by
  intro p t ht
  obtain ⟨U, hU, hp, hUb, V, hV, htV, A, hA, hEq⟩ := hG p t ht
  have htpos : 0 < t := ha.trans_le ht.1
  refine ⟨U, hU, hp, hUb, V ∩ Ioi 0, hV.inter isOpen_Ioi, ⟨htV, htpos⟩,
    (fun z i j => z.1⁻¹ * A z i j), ?_, ?_⟩
  · intro i j
    have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Q.Carrier => z.1⁻¹)
        ((V ∩ Ioi 0) ×ˢ U) := by
      have h1 : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) {0}ᶜ := contDiffOn_inv ℝ
      have h2 := h1.contMDiffOn.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := ℝ) (N := Q.Carrier)).contMDiffOn
        (s := (V ∩ Ioi 0) ×ˢ U) (t := {0}ᶜ)
        (fun z hz => ne_of_gt hz.1.2)
      exact h2
    exact hinv.mul ((hA i j).mono (prod_mono_left inter_subset_left))
  · intro s hs x hx i j
    have hspos : 0 < s := hs.1.2
    change s⁻¹ * A (s, x) i j = _
    rw [hEq s ⟨hs.1.1, hs.2⟩ x hx i j, normFamily_of_pos Q G hspos, scaleMetric_inner]

theorem exists_metricDerivNorm_le_of_metricSmoothUpTo (Q : OrientedThreeStage.{u}) (G : ℝ → Q.Metric) {a ε0 : ℝ}
    (ha : 0 < a) (hε0 : 0 < ε0) (hG : Q.MetricSmoothUpTo G (Icc a (a + ε0))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ ε0 ∧ ∀ t : ℝ, a < t → t ≤ a + ε1 → ∀ (x : Q.Carrier) (j : ℕ), j ≤ 2 →
      metricDerivNorm j (normFamily Q G t) (normFamily Q G a) (normFamily Q G a) x ≤ ε := by
  have hgen : DifferentialGeometry.Geometry.Metric.MetricSmoothUpTo G (Icc a (a + ε0)) :=
    ⟨3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hG.toSmoothMetricFamilyUpTo Q⟩
  obtain ⟨ε1, hε1, hε1ε0, hbound⟩ :=
    DifferentialGeometry.exists_metricDerivNorm_le_of_metricSmoothUpTo
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier) G ha hε0 hgen hε
  refine ⟨ε1, hε1, hε1ε0, ?_⟩
  intro t hat hta x j hj
  have h := hbound t hat hta x j hj
  change metricDerivNorm j
    (DifferentialGeometry.Geometry.Metric.normalizedMetricFamily G t)
    (DifferentialGeometry.Geometry.Metric.normalizedMetricFamily G a)
    (DifferentialGeometry.Geometry.Metric.normalizedMetricFamily G a) x ≤ ε at h
  change metricDerivNorm j (normFamily Q G t) (normFamily Q G a) (normFamily Q G a) x ≤ ε
  exact h

end DifferentialGeometry.RicciFlow.LongTime
