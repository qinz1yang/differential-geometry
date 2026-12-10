module

public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Measure.Area.LeastAreaContinuity
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import DifferentialGeometry.Topology.LoopSpace.Regular
public import DifferentialGeometry.Topology.LoopSpace.RegularContractible
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel

public section

noncomputable section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.LoopSpace
open DifferentialGeometry.Topology.Homotopy.LoopModel

open Bundle Manifold Set MeasureTheory Topology ContinuousMap Function
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Measure.Area

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

def regularLoopEquiv : RegularLoop 𝓘(ℝ, E) Q ≃ DifferentialGeometry.Topology.regularLoop E Q where
  toFun γ := ⟨γ.toContinuousLoop, γ.contMDiff_lift⟩
  invFun γ := ⟨γ.1, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def contractibleRegularLoopEquiv :
    ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) ≃
      DifferentialGeometry.Topology.regularContractibleLoop E Q where
  toFun γ := ⟨regularLoopEquiv γ.1, γ.2⟩
  invFun γ := ⟨regularLoopEquiv.symm γ.1, γ.2⟩
  left_inv γ := by
    refine Subtype.ext ?_
    exact regularLoopEquiv.left_inv γ.1
  right_inv γ := by
    refine Subtype.ext ?_
    exact regularLoopEquiv.right_inv γ.1

section RegularContinuity

variable [CompactSpace Q] [T3Space Q] [Nonempty Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem toLipschitzContractible_regularLoop (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) :
    toLipschitzContractible g γ.1.toContinuousLoop γ.2 (γ.1.isLipschitz g) =
      DifferentialGeometry.Geometry.regularContractibleToLipschitz g
        (contractibleRegularLoopEquiv γ) := by
  refine Subtype.ext ?_
  exact Subtype.ext rfl

theorem regularLeastArea_eq_geometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) :
    regularLeastArea g γ =
      DifferentialGeometry.Geometry.regularLeastArea g (contractibleRegularLoopEquiv γ) := by
  rw [regularLeastArea, DifferentialGeometry.Geometry.regularLeastArea,
    leastArea_eq_leastSpanningArea g _ γ.2 (γ.1.isLipschitz g), toLipschitzContractible_regularLoop]

theorem continuous_regularLeastArea_of_topology (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (e : Q → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p))
    (htop : (instTopologicalSpaceSubtype : TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced contractibleRegularLoopEquiv
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top)))) :
    Continuous (regularLeastArea g) := by
  have hgeo := DifferentialGeometry.Geometry.continuous_regularLeastArea g e he hemb hi
  have hcd : @Continuous (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))
      (DifferentialGeometry.Topology.regularContractibleLoop E Q)
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top))))
      (DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top)))
      (⇑contractibleRegularLoopEquiv) :=
    continuous_induced_dom (f := ⇑contractibleRegularLoopEquiv)
      (t := DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top)))
  have hcont : @Continuous (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) ℝ
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top)))) inferInstance
      (fun γ => DifferentialGeometry.Geometry.regularLeastArea g
        (contractibleRegularLoopEquiv γ)) :=
    @Continuous.comp (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))
      (DifferentialGeometry.Topology.regularContractibleLoop E Q) ℝ
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top))))
      (DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top))) inferInstance
      (⇑contractibleRegularLoopEquiv) (DifferentialGeometry.Geometry.regularLeastArea g)
      hgeo hcd
  have heq : regularLeastArea g =
      fun γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) =>
        DifferentialGeometry.Geometry.regularLeastArea g (contractibleRegularLoopEquiv γ) :=
    funext (regularLeastArea_eq_geometry g)
  rw [heq]
  rw [htop]
  exact hcont

end RegularContinuity

def toTopologyLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
    (γ : RegularLoop 𝓘(ℝ, E) Q) : DifferentialGeometry.Topology.regularLoop E Q :=
  ⟨γ.toContinuousLoop, γ.contMDiff_lift⟩

theorem regularLoopTopologicalSpace_eq_induced_regularLoopTopology
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [Nonempty Q]
    {N : ℕ} (e : SmoothLoopEmbedding (I := 𝓘(ℝ, E)) (Q := Q) N) :
    regularLoopTopologicalSpace (I := 𝓘(ℝ, E)) (Q := Q) =
      TopologicalSpace.induced (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [← continuous_iff_le_induced]
    have hval : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopValue e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) :=
      (ContinuousMap.continuous_postcomp (⟨e.map, e.smooth.continuous⟩ : C(Q, EuclideanSpace ℝ (Fin N)))).comp
        (continuous_fst.comp RegularLoop.continuous_value_jet)
    have hder : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopDerivative e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have hgper : ∀ k : RegularLoop 𝓘(ℝ, E) Q,
          Periodic (fun t : ℝ => deriv (fun r : ℝ =>
            e.map (k.toContinuousLoop (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) t) 1 := by
        intro k
        have h1 : Periodic (fun r : ℝ =>
            e.map (k.toContinuousLoop (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) 1 := by
          intro r
          exact congrArg (fun x => e.map (k.toContinuousLoop x)) (AddCircle.coe_add_period (1 : ℝ) r)
        simpa only [iteratedDeriv_one] using
          DifferentialGeometry.Topology.periodic_iteratedDeriv h1 1
      have hg : Continuous (fun p : RegularLoop 𝓘(ℝ, E) Q × ℝ => deriv (fun r : ℝ =>
          e.map (p.1.toContinuousLoop (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) p.2) := by
        refine DifferentialGeometry.Topology.continuous_of_continuousOn_Icc_of_add_one ?_ ?_
        · have hjet : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q => embeddingFirstJet e γ) :=
            continuous_embeddingFirstJet e
          have hJ : Continuous (fun q : RegularLoop 𝓘(ℝ, E) Q × Icc (0 : ℝ) 1 =>
              (embeddingFirstJet e q.1) q.2) :=
            continuous_eval.comp ((hjet.comp continuous_fst).prodMk continuous_snd)
          have hρ : Continuous (fun p :
              (univ ×ˢ Icc (0 : ℝ) 1 : Set (RegularLoop 𝓘(ℝ, E) Q × ℝ)) =>
              ((p.1.1, ⟨p.1.2, (Set.mem_prod.mp p.2).2⟩) :
                RegularLoop 𝓘(ℝ, E) Q × Icc (0 : ℝ) 1)) :=
            (continuous_subtype_val.fst).prodMk
              ((continuous_subtype_val.snd).subtype_mk fun p => (Set.mem_prod.mp p.2).2)
          have hdom : Continuous (fun p :
              (univ ×ˢ Icc (0 : ℝ) 1 : Set (RegularLoop 𝓘(ℝ, E) Q × ℝ)) =>
              ((embeddingFirstJet e p.1.1)
                ⟨p.1.2, (Set.mem_prod.mp p.2).2⟩).2) :=
            (continuous_snd.comp hJ).comp hρ
          refine continuousOn_iff_continuous_domRestrict.mpr (hdom.congr fun p => ?_)
          exact rfl
        · intro k t
          exact hgper k t
      refine (DifferentialGeometry.Topology.continuous_periodic_family hg hgper).congr fun p => ?_
      exact rfl
    exact (hval.prodMk hder).congr fun γ => rfl
  · rw [regularLoop_topology_eq_embedding e]
    let : TopologicalSpace (RegularLoop 𝓘(ℝ, E) Q) :=
      TopologicalSpace.induced (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) inferInstance
    rw [← continuous_iff_le_induced]
    have hc : Continuous (fun q : (DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
        DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N))) × Icc (0 : ℝ) 1 =>
        (((q.2 : Icc (0 : ℝ) 1) : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_subtype_val : Continuous fun q : Icc (0 : ℝ) 1 => (q : ℝ)).comp continuous_snd)
    let Res : C(DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
        DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)),
        C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
      ContinuousMap.curry ⟨fun q : (DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
          DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N))) × Icc (0 : ℝ) 1 =>
          (q.1.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle), q.1.2 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)),
        ((continuous_eval.comp (((continuous_fst.comp continuous_fst).prodMk hc))).prodMk
          (continuous_eval.comp (((continuous_snd.comp continuous_fst).prodMk hc))))⟩
    have hme : (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        Res (DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ))) = embeddingFirstJet e := by
      funext γ
      exact rfl
    exact hme ▸ (Res.continuous.comp continuous_induced_dom)

theorem regularContractibleLoopTopologicalSpace_eq_induced
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [Nonempty Q]
    {N : ℕ} (e : SmoothLoopEmbedding (I := 𝓘(ℝ, E)) (Q := Q) N) :
    (instTopologicalSpaceSubtype :
        TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced (contractibleRegularLoopEquiv (E := E) (Q := Q))
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e.map
          (e.smooth.of_le (by exact_mod_cast le_top))) := by
  have hsub : (instTopologicalSpaceSubtype :
      TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced
        (Subtype.val : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) →
          RegularLoop 𝓘(ℝ, E) Q)
        (regularLoopTopologicalSpace (I := 𝓘(ℝ, E)) (Q := Q)) := rfl
  rw [hsub, regularLoopTopologicalSpace_eq_induced_regularLoopTopology e,
    DifferentialGeometry.Topology.regularContractibleLoopTopology,
    DifferentialGeometry.Topology.regularLoopTopology]
  rw [induced_compose, induced_compose, induced_compose]
  rfl

theorem continuous_regularLeastArea_stdModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [T3Space Q] [Nonempty Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    Continuous (regularLeastArea g) := by
  obtain ⟨N, e, he, hs, hd⟩ :=
    _root_.exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  exact continuous_regularLeastArea_of_topology g e he hs.isEmbedding hd
    (regularContractibleLoopTopologicalSpace_eq_induced ⟨e, he, hs, hd⟩)


theorem continuous_regularLeastArea
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) : Continuous (regularLeastArea g) := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : Nonempty c.Q := ⟨c.equiv (Classical.choice (inferInstance : Nonempty Q))⟩
  have _ : T3Space c.Q := inferInstance
  let Ψ : c.Q ≃ₘ⟮𝓘(ℝ, E), I⟯ Q := c.equiv.symm
  let Φc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  let Ψc : C(c.Q, Q) := ⟨fun x => Ψ x, Ψ.continuous⟩
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ
  have hcont' : Continuous (regularLeastArea g') := continuous_regularLeastArea_stdModel g'
  let T : ContractibleRegularLoop (I := I) (Q := Q) →
      ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := c.Q) :=
    fun γ => ⟨RegularLoop.postcompose Φc c.equiv.contMDiff γ.1,
      γ.2.postcompose Φc⟩
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact (continuous_regularLoop_postcompose Φc c.equiv.contMDiff).comp continuous_subtype_val
  have hcomp : ∀ γ' : ContinuousFreeLoop Q, Ψc.comp (Φc.comp γ') = γ' := by
    intro γ'
    exact ContinuousMap.ext fun θ => Ψ.apply_symm_apply (γ' θ)
  have hfun : regularLeastArea g = fun γ => regularLeastArea g' (T γ) := by
    funext γ
    simp only [regularLeastArea, leastArea]
    refine congrArg sInf ?_
    have h1 : competitorAreas g γ.1.toContinuousLoop =
        competitorAreas g' (Φc.comp γ.1.toContinuousLoop) := by
      rw [← hcomp γ.1.toContinuousLoop]
      exact (competitorAreas_pullbackDiffeo g Ψ (Φc.comp γ.1.toContinuousLoop)).symm
    exact h1
  rw [hfun]
  exact hcont'.comp hT

end DifferentialGeometry.Geometry.Measure.Area
