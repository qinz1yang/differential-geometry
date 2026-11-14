module

public import DifferentialGeometry.Geometry.Hyperbolic.ThinBoundaryDensity
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality

@[expose] public section

open DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {H : FiniteVolumeHyperbolicModel.{u}}
  (T : HyperbolicTruncation H) (i : Fin T.count)

theorem rawNorm_eq_all (g : SmoothRiemannianMetric W.model W.Carrier)
    (f : H.Carrier → W.Carrier) (Uo : Opens H.Carrier)
    (hrange : ∀ p ∈ cuspDomain, T.cuspMap i p ∈ Uo)
    (hf : ContMDiffOn (𝓡 3) W.model ∞ f Uo)
    (himm : ∀ y ∈ Uo, Function.Injective (mfderiv (𝓡 3) W.model f y)) (k : ℕ)
    (p : CuspHalfSpace) (hp : p ∈ cuspDomain) :
    tensor0SFiberNorm (T.cusp i).metric p (2 + k)
        (iteratedMetricCovariantDerivative (T.cusp i).metric 2
          (DifferentialGeometry.RicciFlow.LongTime.rawPullbackError g (T.cusp i).metric (f ∘ T.cuspMap i)) k p) =
      tensor0SFiberNorm H.metric (T.cuspMap i p) (2 + k)
        (iteratedMetricCovariantDerivative H.metric 2
          (DifferentialGeometry.RicciFlow.LongTime.rawPullbackError g H.metric f) k (T.cuspMap i p)) := by
  classical
  have hrangeD : ∀ y ∈ (DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens : Set CuspHalfSpace), T.cuspMap i y ∈ Uo := hrange
  have hfe : ContMDiffOn halfCollarModel W.model ∞ (f ∘ T.cuspMap i) DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens :=
    hf.comp (T.cuspEmbedding i).contMDiff.contMDiffOn hrangeD
  have himme : ∀ y ∈ (DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens : Set CuspHalfSpace),
      Function.Injective (mfderiv halfCollarModel W.model (f ∘ T.cuspMap i) y) := by
    intro y hy v w h
    have hyU : T.cuspMap i y ∈ Uo := hrangeD y hy
    have hfd : MDifferentiableAt (𝓡 3) W.model f (T.cuspMap i y) :=
      (hf.contMDiffAt (Uo.isOpen.mem_nhds hyU)).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hφd : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) y :=
      (T.cuspEmbedding i).contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    rw [mfderiv_comp y hfd hφd] at h
    exact cuspMap_immersion T i y (himm _ hyU h)
  have hcusp := fun x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens =>
    DifferentialGeometry.RicciFlow.LongTime.rawNorm_eq_metricDerivNorm g (T.cusp i).metric (f ∘ T.cuspMap i) DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens hfe
      himme k x
  have hH := fun y : Uo =>
    DifferentialGeometry.RicciFlow.LongTime.rawNorm_eq_metricDerivNorm g H.metric f Uo hf himm k y
  let A : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens → ℝ := fun x => metricDerivNorm k
    (g.pullbackOfImmersion (I := halfCollarModel) (fun z : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens => (f ∘ T.cuspMap i) z)
      (DifferentialGeometry.RicciFlow.LongTime.contMDiff_restrict _ _ hfe) (fun z => by
        intro v w hvw
        exact himme z z.property
          ((DifferentialGeometry.RicciFlow.LongTime.mfderiv_comp_val _ _ hfe z v).symm.trans
            (hvw.trans (DifferentialGeometry.RicciFlow.LongTime.mfderiv_comp_val _ _ hfe z w)))))
    ((T.cusp i).metric.restrictOpen DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens)
    ((T.cusp i).metric.restrictOpen DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens) x
  let B : Uo → ℝ := fun y => metricDerivNorm k
    (g.pullbackOfImmersion (I := 𝓡 3) (fun z : Uo => f z) (DifferentialGeometry.RicciFlow.LongTime.contMDiff_restrict _ _ hf)
      (fun z => by
        intro v w hvw
        exact himm z z.property
          ((DifferentialGeometry.RicciFlow.LongTime.mfderiv_comp_val _ _ hf z v).symm.trans
            (hvw.trans (DifferentialGeometry.RicciFlow.LongTime.mfderiv_comp_val _ _ hf z w)))))
    (H.metric.restrictOpen Uo) (H.metric.restrictOpen Uo) y
  have hA : Continuous A := DifferentialGeometry.RicciFlow.LongTime.continuous_metricDerivNorm _ _ _ k
  have hB : Continuous B := DifferentialGeometry.RicciFlow.LongTime.continuous_metricDerivNorm _ _ _ k
  let ι : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens → Uo := fun x => ⟨T.cuspMap i x, hrangeD _ x.2⟩
  have hι : Continuous ι :=
    Continuous.subtype_mk ((T.cuspEmbedding i).contMDiff.continuous.comp continuous_subtype_val) _
  have hAB : A = B ∘ ι := by
    have hcl : closure {y : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | 0 < (y : CuspHalfSpace).2.val 0} = univ :=
      eq_univ_of_forall DifferentialGeometry.Geometry.Hyperbolic.dense_interior_cuspDomain
    have hclosed : IsClosed {x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | A x = (B ∘ ι) x} :=
      isClosed_eq hA (hB.comp hι)
    have hsub : {y : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | 0 < (y : CuspHalfSpace).2.val 0} ⊆
        {x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | A x = (B ∘ ι) x} := by
      intro y hy
      have hyI : (y : CuspHalfSpace) ∈ cuspInterior :=
        ⟨hy, y.2⟩
      have h1 := interior_rawNorm_eq T i g f Uo hrange hf himm k ⟨y, hyI⟩
      have h2 := hcusp y
      have h3 := hH (ι y)
      change A y = B (ι y)
      change _ = _ at h2
      exact (h2.symm.trans (h1.trans h3)).symm.symm
    have := closure_minimal hsub hclosed
    rw [hcl] at this
    funext x
    exact this (mem_univ x)
  have := congrFun hAB ⟨p, hp⟩
  exact (hcusp ⟨p, hp⟩).trans (this.trans (hH (ι ⟨p, hp⟩)).symm)

theorem cuspMetricErrorBound_of_H (g : SmoothRiemannianMetric W.model W.Carrier)
    (K : ℕ) (δ : ℝ) (f : H.Carrier → W.Carrier) (Uo : Opens H.Carrier)
    (hrange : ∀ p ∈ cuspDomain, T.cuspMap i p ∈ Uo)
    (hf : ContMDiffOn (𝓡 3) W.model ∞ f Uo)
    (himm : ∀ y ∈ Uo, Function.Injective (mfderiv (𝓡 3) W.model f y))
    (herr : ∀ k : ℕ, k ≤ K → ∀ p ∈ cuspDomain,
      tensor0SFiberNorm H.metric (T.cuspMap i p) (2 + k)
        (iteratedMetricCovariantDerivative H.metric 2
          (DifferentialGeometry.RicciFlow.LongTime.rawPullbackError g H.metric f) k (T.cuspMap i p)) ≤ δ) :
    cuspMetricErrorBound g K δ (T.cusp i) (f ∘ T.cuspMap i) := fun k hk p hp =>
  (rawNorm_eq_all T i g f Uo hrange hf himm k p hp).trans_le (herr k hk p hp)

end DifferentialGeometry.Geometry.Collapse
