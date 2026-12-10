module

public import DifferentialGeometry.Analysis.Calculus.Manifold.ValZeroDerivative
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.NegativePlane
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureScaleGeometry
public import DifferentialGeometry.Geometry.Hyperbolic.CuspProductLength
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPremises
public import DifferentialGeometry.Geometry.Metric.BasicBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem exists_carrier_gram_pos (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (x : W.Carrier) :
    ∃ v w : TangentSpace W.model x, 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2 := by
  refine ⟨(EuclideanSpace.single 0 1 : TangentSpace W.model x), EuclideanSpace.single 1 1,
    Geometry.Metric.gram_pos_of_sub_smul_ne_zero g x ?_ fun t h => ?_⟩
  · intro h
    change (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = 0 at h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    simp at h0
  · change (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) -
      t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = 0 at h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
    simp at h1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CuspEmbedding.riemannianEDistOf_height_zero_one_le (e : CuspEmbedding W g K δ X)
    (x : Topology.Torus) :
    riemannianEDistOf g (e.toFun (x, halfZero)) (e.toFun (x, halfSpaceOneLift 1)) ≤
      ENNReal.ofReal (Real.sqrt (1 + δ)) := by
  let : RiemannianBundle (fun z : W.Carrier => TangentSpace W.model z) := ⟨g.toRiemannianMetric⟩
  let c : ℝ → CuspHalfSpace := fun s => (x, halfSpaceOneLift s)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) halfCollarModel 1 c (Icc 0 1) :=
    (contMDiffOn_const.prodMk (contMDiffOn_halfSpaceOneLift.mono Icc_subset_Ici_self)).of_le
      (by norm_cast)
  have hcd : MapsTo c (Icc 0 1) cuspDomain := by
    intro s hs
    change (halfSpaceOneLift s).val 0 < cuspDepth
    rw [halfSpaceOneLift_val_zero]
    change max s 0 < (100 : ℝ)
    exact max_lt (by linarith [hs.2]) (by norm_num)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) W.model 1 (e.toFun ∘ c) (Icc 0 1) :=
    (e.contMDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 K)).comp hc hcd
  have hc0 : c 0 = (x, halfZero) := by
    refine Prod.ext rfl ?_
    have h := DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self halfZero
    rwa [show (halfZero : EuclideanHalfSpace 1).val 0 = 0 from rfl] at h
  have hd := riemannianEDist_le_pathELength (I := W.model) hγ (x := e.toFun (x, halfZero))
    (y := e.toFun (x, halfSpaceOneLift 1)) (by simp only [comp_apply, hc0]) rfl zero_le_one
  change Manifold.riemannianEDist W.model
    (e.toFun (x, halfZero)) (e.toFun (x, halfSpaceOneLift 1)) ≤
      ENNReal.ofReal (Real.sqrt (1 + δ))
  refine hd.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) W.model (e.toFun ∘ c) t 1‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (1 + δ)) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) halfCollarModel c t :=
      (hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hed : MDifferentiableAt halfCollarModel W.model e.toFun (c t) :=
      (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds (hcd htI))).mdifferentiableAt
        (by simp)
    set v := mfderiv 𝓘(ℝ, ℝ) halfCollarModel c t 1 with hv
    have hv1 : v.1 = 0 := by
      have hfst : mfderiv 𝓘(ℝ, ℝ) torusModel (Prod.fst ∘ c) t 1 = v.1 := by
        rw [mfderiv_comp t mdifferentiableAt_fst hdiff, mfderiv_fst]
        rfl
      rw [← hfst]
      have hconst : Prod.fst ∘ c = fun _ => x := rfl
      rw [hconst, mfderiv_const]
      rfl
    have hv2 : v.2 0 = 1 := by
      have hsnd := (hasMFDerivAt_snd (c t)).comp t hdiff.hasMFDerivAt
      have hderiv := (hasDerivAt_val_zero_of_hasMFDerivAt hsnd).deriv
      have hmax : deriv (fun s => ((Prod.snd ∘ c) s).val 0) t = 1 := by
        have heq : (fun s => ((Prod.snd ∘ c) s).val 0) =ᶠ[𝓝 t] fun s => s := by
          filter_upwards [Ioi_mem_nhds ht.1] with s hs
          change (halfSpaceOneLift s).val 0 = s
          rw [halfSpaceOneLift_val_zero, max_eq_left (le_of_lt hs)]
        rw [heq.deriv_eq, deriv_id'']
      rw [hderiv] at hmax
      exact hmax
    have hvert := e.pullback_inner_vertical_le (hcd htI) v hv1
    rw [hv2, one_pow, mul_one] at hvert
    rw [mfderiv_comp t hed hdiff, ← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hvert)
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) W.model (e.toFun ∘ c) t 1‖ₑ
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 + δ)) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal (Real.sqrt (1 + δ)) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, _root_.ENNReal.ofReal_one, mul_one]

theorem NearlyCuspidalBoundary.distanceToBoundary_lt_top (B : NearlyCuspidalBoundary W g K δ)
    [ConnectedSpace W.Carrier] (p : W.Carrier) : distanceToBoundary W g p < ⊤ := by
  obtain ⟨b, hb⟩ := B.boundary_nonempty
  exact (iInf_le (fun q : W.model.boundary W.Carrier => riemannianEDistOf g p q) ⟨b, hb⟩).trans_lt
    (lt_top_iff_ne_top.mpr (riemannianEDistOf_ne_top g p b))

theorem NearlyCuspidalBoundary.exists_height_one_point (B : NearlyCuspidalBoundary W g K δ)
    {p : W.Carrier} {D : ℝ} (hD : distanceToBoundary W g p < ENNReal.ofReal D) :
    ∃ i, ∃ x : Topology.Torus, riemannianEDistOf g p ((B.collar i).toFun (x, halfSpaceOneLift 1)) ≤
      ENNReal.ofReal (D + Real.sqrt (1 + δ)) := by
  obtain ⟨⟨b, hb⟩, hpb⟩ := iInf_lt_iff.mp hD
  obtain ⟨i, x, -, rfl⟩ := B.exists_face_of_mem_boundary hb
  have hD0 : 0 ≤ D := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp h))] at hD
    exact absurd hD (not_lt.mpr zero_le)
  refine ⟨i, x, ?_⟩
  calc riemannianEDistOf g p ((B.collar i).toFun (x, halfSpaceOneLift 1))
      ≤ riemannianEDistOf g p ((B.collar i).toFun (x, halfZero)) +
          riemannianEDistOf g ((B.collar i).toFun (x, halfZero))
            ((B.collar i).toFun (x, halfSpaceOneLift 1)) := riemannianEDistOf_triangle g _ _ _
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal (Real.sqrt (1 + δ)) :=
        add_le_add hpb.le ((B.collar i).riemannianEDistOf_height_zero_one_le x)
    _ = ENNReal.ofReal (D + Real.sqrt (1 + δ)) :=
        (ENNReal.ofReal_add hD0 (Real.sqrt_nonneg _)).symm

theorem NearlyCuspidalBoundary.curvatureRadius_le_distanceToBoundary_add_three
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hneg : ∀ (i : Fin B.count) (x : Topology.Torus)
      (u w : TangentSpace W.model ((B.collar i).toFun (x, halfSpaceOneLift 1))),
      metricRm04StandardAt g ((B.collar i).toFun (x, halfSpaceOneLift 1)) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    (p : W.Carrier) :
    CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3 := by
  rcases eq_top_or_lt_top (distanceToBoundary W g p) with htop | hlt
  · rw [htop, top_add]
    exact le_top
  have hs : Real.sqrt (1 + δ) ≤ 101 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set D : ℝ := (distanceToBoundary W g p).toReal + ε with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hdD : distanceToBoundary W g p < ENNReal.ofReal D := by
    rw [hDdef, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.lt_add_right hlt.ne (by exact_mod_cast hε.ne')
  obtain ⟨i, x, hq⟩ := B.exists_height_one_point hdD
  obtain ⟨v, w, hgram⟩ := exists_carrier_gram_pos W g ((B.collar i).toFun (x, halfSpaceOneLift 1))
  have hR := curvatureRadius_le_add_three_of_negative_plane g hD0
    (hq.trans (ENNReal.ofReal_le_ofReal (by linarith))) v w hgram (hneg i x v w)
  refine hR.trans (le_of_eq ?_)
  rw [hDdef, show (distanceToBoundary W g p).toReal + ε + 3 =
      (distanceToBoundary W g p).toReal + 3 + ε by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hlt.ne,
    ENNReal.ofReal_coe_nnreal]

theorem NearlyCuspidalBoundary.curvatureRadius_lt_top (B : NearlyCuspidalBoundary W g K δ)
    [ConnectedSpace W.Carrier] (hδ : δ ≤ 1 / 100)
    (hneg : ∀ (i : Fin B.count) (x : Topology.Torus)
      (u w : TangentSpace W.model ((B.collar i).toFun (x, halfSpaceOneLift 1))),
      metricRm04StandardAt g ((B.collar i).toFun (x, halfSpaceOneLift 1)) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    (p : W.Carrier) : CurvatureRadius.curvatureRadius g p < ⊤ :=
  (B.curvatureRadius_le_distanceToBoundary_add_three hδ hneg p).trans_lt
    (ENNReal.add_lt_top.mpr ⟨B.distanceToBoundary_lt_top p, ENNReal.ofReal_lt_top⟩)

end DifferentialGeometry.Geometry.Collapse
