module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Hyperbolic.CuspTorusArea
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBounds
public import DifferentialGeometry.Topology.Manifold.ThinBoundaryPreimage
public import DifferentialGeometry.Geometry.Geodesic.ShortGeodesicScale
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspBoundaryInst
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

open DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

def CuspEmbedding.ofSlice {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (cusp : HyperbolicCusp) (toFun : CuspHalfSpace → W.Carrier)
    (contMDiffOn : ContMDiffOn halfCollarModel W.model (K + 1) toFun cuspDomain)
    (isEmbedding : _root_.Topology.IsEmbedding (fun p : cuspDomain => toFun p))
    (immersion : ∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel W.model toFun p))
    (boundary_image : Set.range (fun t : Topology.Torus => toFun (t, halfZero)) = X)
    (hX : X ⊆ W.model.boundary W.Carrier)
    (metric_error : cuspMetricErrorBound g K δ cusp toFun) :
    CuspEmbedding W g K δ X where
  cusp := cusp
  toFun := toFun
  contMDiffOn := contMDiffOn
  isEmbedding := isEmbedding
  immersion := immersion
  boundary_image := boundary_image
  boundary_preimage := fun {_} hp => Topology.Manifold.boundary_preimage
    (contMDiffOn.continuousOn.mono le_rfl)
    (fun x hx y hy hxy => congrArg Subtype.val (isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
    (fun t => hX (boundary_image ▸ ⟨t, rfl⟩)) hp
  metric_error := metric_error

def NearlyCuspidalBoundary.ofCollars {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (n : ℕ) (hn : 0 < n) (X : Fin n → Set W.Carrier)
    (e : ∀ i, CuspEmbedding W g K δ (X i))
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hcover : ⋃ i, X i = W.model.boundary W.Carrier)
    (D : ℝ) (hD : 0 ≤ D) (hbound : ∀ i (x y : Topology.Torus),
      riemannianEDistOf (e i).cusp.torusMetric x y ≤ ENNReal.ofReal D) :
    NearlyCuspidalBoundary W g K (max δ (Real.sqrt (1 + δ) * D)) where
  count := n
  count_pos := hn
  component := X
  connected := fun i => by
    rw [← (e i).boundary_image]
    exact isConnected_range (by
      have hc : Continuous (fun t : Topology.Torus => ((t, halfZero) : CuspHalfSpace)) :=
        continuous_id.prodMk continuous_const
      exact ((e i).contMDiffOn.continuousOn.comp_continuous hc
        (fun t => by change (0 : ℝ) < 100; norm_num)))
  closed := fun i => by
    rw [← (e i).boundary_image]
    have hc : Continuous (fun t : Topology.Torus => ((t, halfZero) : CuspHalfSpace)) :=
      continuous_id.prodMk continuous_const
    exact (isCompact_range ((e i).contMDiffOn.continuousOn.comp_continuous hc
      (fun t => by change (0 : ℝ) < 100; norm_num))).isClosed
  disjoint := hdisj
  covers := hcover
  diameter := fun i x hx y hy => by
    rw [← (e i).boundary_image] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', rfl⟩ := hy
    have hp (v : Topology.Torus) : ((v, halfZero) : CuspHalfSpace) ∈ cuspDomain := by
      change (0 : ℝ) < 100; norm_num
    have hu := (e i).riemannianEDistOf_le_flat (hp t) (hp t')
    refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
    have hδ : 0 ≤ δ := (e i).delta_nonneg
    have hreal := ENNReal.toReal_mono (by simp) (hbound i t t')
    have h0 : ((halfZero : EuclideanHalfSpace 1).val 0 - (halfZero : EuclideanHalfSpace 1).val 0) = 0 :=
      sub_self _
    have hd0 : 0 ≤ (riemannianEDistOf (e i).cusp.torusMetric t t').toReal := ENNReal.toReal_nonneg
    have hdD : (riemannianEDistOf (e i).cusp.torusMetric t t').toReal ≤ D := by
      have := ENNReal.toReal_mono (by simp) (hbound i t t')
      rwa [ENNReal.toReal_ofReal hD] at this
    refine le_trans ?_ (le_max_right _ _)
    change Real.sqrt (1 + δ) * Real.sqrt (((halfZero : EuclideanHalfSpace 1).val 0 -
      (halfZero : EuclideanHalfSpace 1).val 0) ^ 2 +
      (riemannianEDistOf (e i).cusp.torusMetric t t').toReal ^ 2) ≤ _
    rw [h0, zero_pow (by norm_num), zero_add, Real.sqrt_sq hd0]
    exact mul_le_mul_of_nonneg_left hdD (Real.sqrt_nonneg _)
  collar := fun i => (e i).weaken (le_max_left _ _)

theorem deepTorus_edist (H : HyperbolicCusp) (S D₀ : ℝ)
    (h : ∀ x y : Topology.Torus, riemannianEDistOf H.torusMetric x y ≤ ENNReal.ofReal D₀) (x y : Topology.Torus) :
    riemannianEDistOf (DifferentialGeometry.Geometry.Riemannian.Geodesic.deepCusp H S).torusMetric x y ≤
      ENNReal.ofReal (Real.exp (-S / 2) * D₀) := by
  change riemannianEDistOf (scaleMetric (Real.exp (-S)) (Real.exp_pos _) H.torusMetric) x y ≤ _
  rw [edistOf_scale, ← Real.exp_half, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (h x y)

section Inhabitant

def doubleCuspEmbeddingOfSlice (a : ℝ) (ha : 0 < a) (K : ℕ) (i : Fin 2) :
    CuspEmbedding annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K 0
      (Collapse.cuspTruncationBoundaryComponent.{u} i) :=
  DifferentialGeometry.Geometry.Collapse.CuspEmbedding.ofSlice (doubleCuspEmbedding.{u} a ha K i).cusp
    (doubleCuspEmbedding.{u} a ha K i).toFun (doubleCuspEmbedding.{u} a ha K i).contMDiffOn
    (doubleCuspEmbedding.{u} a ha K i).isEmbedding (doubleCuspEmbedding.{u} a ha K i).immersion
    (doubleCuspEmbedding.{u} a ha K i).boundary_image
    (fun _ hx => cuspTruncationBoundaryComponent_cover.{u} ▸ mem_iUnion.mpr ⟨i, hx⟩)
    (doubleCuspEmbedding.{u} a ha K i).metric_error

def doubleCuspNearlyCuspidalBoundary_of_collars (a : ℝ) (ha : 0 < a) (K : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ x y : Topology.Torus, riemannianEDistOf standardCuspTorusMetric x y ≤ ENNReal.ofReal D) :
    NearlyCuspidalBoundary annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K
      (max 0 (Real.sqrt (1 + 0) * (a * D))) :=
  DifferentialGeometry.Geometry.Collapse.NearlyCuspidalBoundary.ofCollars 2 (by norm_num) Collapse.cuspTruncationBoundaryComponent.{u}
    (fun i => doubleCuspEmbeddingOfSlice.{u} a ha K i) doubleCuspBoundary_disjoint
    cuspTruncationBoundaryComponent_cover.{u} (a * D) (mul_nonneg ha.le hD) (fun i x y => by
      change riemannianEDistOf (doubleCuspEmbedding.{u} a ha K i).cusp.torusMetric x y ≤ _
      rw [doubleCuspEmbedding_torusMetric, edistOf_scale, Real.sqrt_sq ha.le,
        ENNReal.ofReal_mul ha.le]
      exact mul_le_mul' le_rfl (hbound x y))

theorem doubleCuspNearlyCuspidalBoundary_count_of_collars (a : ℝ) (ha : 0 < a) (K : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ x y : Topology.Torus, riemannianEDistOf standardCuspTorusMetric x y ≤ ENNReal.ofReal D) :
    (DifferentialGeometry.Geometry.Collapse.doubleCuspNearlyCuspidalBoundary_of_collars.{u} a ha K D hD hbound).count = 2 := rfl

theorem exists_doubleCuspNearlyCuspidalBoundary_of_collars (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : ℝ) (ha : 0 < a) (B : NearlyCuspidalBoundary annulusCircleCarrier.{u}
        (doubleCuspMetric.{u} a ha) K δ), B.count = 2 := by
  obtain ⟨D, hD, hb⟩ := exists_standardCuspTorus_diameter
  obtain ⟨a, ha, -, haD⟩ := exists_doubleCuspScale hD hδ
  refine ⟨a, ha, (DifferentialGeometry.Geometry.Collapse.doubleCuspNearlyCuspidalBoundary_of_collars.{u} a ha K D hD.le hb).weaken ?_, rfl⟩
  rw [add_zero, Real.sqrt_one, one_mul]
  exact max_le hδ.le haD

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
