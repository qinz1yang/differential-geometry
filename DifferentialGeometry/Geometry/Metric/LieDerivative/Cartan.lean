module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.LieDerivative



open _root_.Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metric_compat_coord_identity
    (g : SmoothRiemannianMetric I M)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (Coordinates.chartGramOnE (I := I) g α i j) (extChartAt I α x) =
      (∑ l : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k i l (extChartAt I α x) *
            Coordinates.chartGramOnE (I := I) g α l j (extChartAt I α x))
      + (∑ l : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k j l (extChartAt I α x) *
            Coordinates.chartGramOnE (I := I) g α l i (extChartAt I α x)) := by
  have hint : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    (mem_chartLeviCivitaGoodSet_iff.mp hx).2.2
  exact
    Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split (I := I) g α i j k hint

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma trivToE_self_apply (x : M) (v : TangentSpace I x) :
    trivToE (I := I) x x v = v := by
  classical
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
    (x₀ := x) (x := x) (mem_chart_source H x)
  have h2 : (trivToE (I := I) x x : TangentSpace I x →L[ℝ] E) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [show (trivToE (I := I) x x : TangentSpace I x →L[ℝ] E) =
          (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x from rfl]
    rw [h]; exact mfderiv_extChartAt_self (I := I) (x := x)
  rw [show trivToE (I := I) x x v = (trivToE (I := I) x x : TangentSpace I x →L[ℝ] E) v
        from rfl, h2]; rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma cartan_trivFromE_self_apply (x : M) (w : E) :
    trivFromE (I := I) x x w = w := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have h := (trivializationAt E (TangentSpace (I)) (x)).continuousLinearMapAt_symmL (R := ℝ) hbase w
  rwa [trivToE_self_apply (I := I) x (trivFromE (I := I) x x w)] at h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma chartCoeffOnE_self_eq_basis_comp_pullback_eventuallyEq
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    (chartCoeffOnE (I := I) x W i) =ᶠ[nhds (extChartAt I x x)]
      ((((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap : E →L[ℝ] ℝ) ∘
        chartESectionRepr (I := I) x (W : ∀ x : M, TangentSpace I x) ∘
        (extChartAt I x).symm) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good
  refine Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨interior ((extChartAt I x).target : Set E),
      isOpen_interior.mem_nhds hint, ?_⟩
  intro y hy_int
  have hy_target : y ∈ (extChartAt I x).target := interior_subset hy_int
  have hy_base : (extChartAt I x).symm y ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    have hsource : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy_target
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  change chartCoeffOnE (I := I) x W i y =
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
      (chartESectionRepr (I := I) x (W : ∀ x : M, TangentSpace I x)
        ((extChartAt I x).symm y))
  change (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      ((trivializationAt E (TangentSpace I) x)
        ⟨((extChartAt I x).symm y), W ((extChartAt I x).symm y)⟩).2 i = _
  rw [← chartE_section_repr_eq_trivialization_snd (I := I) x
        (W : ∀ x : M, TangentSpace I x) hy_base]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma differentiableAt_chartE_pullback_self
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    DifferentiableAt ℝ
      (chartESectionRepr (I := I) x (W : ∀ x : M, TangentSpace I x) ∘
        (extChartAt I x).symm) (extChartAt I x x) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hW_at : MDiffAt (T% fun y => W y) x := W.mdifferentiableAt
  exact differentiableAt_chartE_pullback_of_mdifferentiableAt (I := I) x hx_good hW_at

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chart_christoffel_expansion_of_nabla_on_vf
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v : TangentSpace I x)
    (i : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v)) i =
      (∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W i)
              (extChartAt I x x))
      + (∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j *
              ChartBridge.Christoffel.chartChristoffel (I := I) g x j k i (extChartAt I x x) *
              chartCoeff (I := I) x W k x) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hW_at : MDiffAt (T% fun y => W y) x := W.mdifferentiableAt
  have hLC_apply :
      (leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v =
        chartLeviCivita (I := I) g x (W : ∀ x : M, TangentSpace I x) x v :=
    leviCivitaConnection_chart_apply (I := I) g x hx_good hW_at v
  rw [hLC_apply]
  rw [chartLeviCivita_apply (I := I) g x (W : ∀ x : M, TangentSpace I x) hx_good v]
  rw [cartan_trivFromE_self_apply (I := I) x _]
  rw [map_add, Finsupp.add_apply]
  congr 1
  · rw [trivToE_self_apply (I := I) x v]
    set u : E := v with hu_def
    set F : E → E := chartESectionRepr (I := I) x (W : ∀ x : M, TangentSpace I x) ∘
        (extChartAt I x).symm with hF_def
    have hudecomp : u = ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr u) j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j :=
      (Module.Basis.sum_repr (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) u).symm
    have hfderiv_sum :
        fderiv ℝ F (extChartAt I x x) u =
          ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr u) j • fderiv ℝ F (extChartAt I x x)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
      conv_lhs => rw [hudecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [(fderiv ℝ F (extChartAt I x x)).map_smul]
    rw [hfderiv_sum]
    rw [show
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (∑ j : Fin (Module.finrank ℝ E), ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr u) j •
          fderiv ℝ F (extChartAt I x x) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) i =
      ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr u) j *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (fderiv ℝ F (extChartAt I x x)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) i from by
      rw [map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [show ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (fderiv ℝ F (extChartAt I x x)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) i =
        (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap)
          (fderiv ℝ F (extChartAt I x x) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) from by
      rw [← Module.Basis.coord_apply]; rfl]
    rw [← ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.fderiv (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap)]
    rw [← fderiv_comp (x := extChartAt I x x)
          (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).differentiableAt
          (differentiableAt_chartE_pullback_self (I := I) W x)]
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    have hev := chartCoeffOnE_self_eq_basis_comp_pullback_eventuallyEq (I := I) W x i
    rw [hev.fderiv_eq]
  · rw [christoffelCorrection_apply (I := I) g x x
          (chartESectionRepr (I := I) x (W : ∀ x : M, TangentSpace I x) x) v]
    rw [trivToE_self_apply (I := I) x v]
    rw [show ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (∑ i' : Fin (Module.finrank ℝ E),
            ∑ j' : Fin (Module.finrank ℝ E),
              ∑ k' : Fin (Module.finrank ℝ E),
                (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                      (chartESectionRepr (I := I) x
                        (W : ∀ x : M, TangentSpace I x) x)) j' *
                    ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' k' (extChartAt I x x)) •
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k')) i =
        ∑ i' : Fin (Module.finrank ℝ E),
          ∑ j' : Fin (Module.finrank ℝ E),
            ∑ k' : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                    (chartESectionRepr (I := I) x
                      (W : ∀ x : M, TangentSpace I x) x)) j' *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' k' (extChartAt I x x)) *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k')) i from by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]]
    have hrepr_basis : ∀ (r s : Fin (Module.finrank ℝ E)),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) r)) s =
          if r = s then (1 : ℝ) else 0 := by
      intro r s
      rw [Module.Basis.repr_self]
      by_cases h : r = s
      · subst h; simp
      · simp [h]
    have hkc : ∀ (i' j' : Fin (Module.finrank ℝ E)),
        (∑ k' : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                  (chartESectionRepr (I := I) x
                    (W : ∀ x : M, TangentSpace I x) x)) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' k' (extChartAt I x x)) *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k')) i) =
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' i (extChartAt I x x) *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (chartESectionRepr (I := I) x
              (W : ∀ x : M, TangentSpace I x) x)) j' := by
      intro i' j'
      rw [Finset.sum_eq_single i
        (fun k' _ hne => by
          rw [hrepr_basis k' i, ite_eq_right hne]; ring)
        (fun hm => (hm (Finset.mem_univ i)).elim)]
      rw [hrepr_basis i i, ite_eq_left rfl]
      ring
    rw [show
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                  (chartESectionRepr (I := I) x
                    (W : ∀ x : M, TangentSpace I x) x)) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' k' (extChartAt I x x)) *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k')) i =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i' *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x i' j' i (extChartAt I x x) *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (chartESectionRepr (I := I) x
                (W : ∀ x : M, TangentSpace I x) x)) j'
      from Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => hkc i' j'))]
    have hrepr_chartCoeff : ∀ (j' : Fin (Module.finrank ℝ E)),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (chartESectionRepr (I := I) x
            (W : ∀ x : M, TangentSpace I x) x)) j' =
        chartCoeff (I := I) x W j' x := by
      intro j'
      rw [chartE_section_repr_eq_trivialization_snd (I := I) x
            (W : ∀ x : M, TangentSpace I x) hx_base]
      rfl
    refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => ?_))
    rw [hrepr_chartCoeff j']

omit [SigmaCompactSpace M] [T2Space M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem cartan_formula_chart_algebra
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    chartLieDerivMetricMatrix (I := I) g W x i j x =
      (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
            ((∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
                    (extChartAt I x x) *
                    (if l = k then (1 : ℝ) else 0))
              + (∑ l : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x)))
      + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
            ((∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
                    (extChartAt I x x) *
                    (if l = k then (1 : ℝ) else 0))
              + (∑ l : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x))) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_source : x ∈ (extChartAt I x).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx_good
  rw [chartLieDerivMetricMatrix_def (I := I) g W x i j x]
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      Coordinates.chartGramOnE (I := I) g x a b (extChartAt I x x) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x a b := by
    intro a b
    unfold Coordinates.chartGramOnE
    rw [(extChartAt I x).left_inv hx_source]
  have hmc : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (Coordinates.chartGramOnE (I := I) g x i j) (extChartAt I x x) =
        (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
            Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x))
        + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
            Coordinates.chartGramOnE (I := I) g x l i (extChartAt I x x)) := fun k =>
    metric_compat_coord_identity (I := I) g x hx_good i j k
  have hcoll1 : ∀ k : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x) *
          (if l = k then (1 : ℝ) else 0)) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x) := by
    intro k
    rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl]; ring)
      (fun hm => (hm (Finset.mem_univ k)).elim)]
    simp
  have hcoll2 : ∀ k : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x) *
          (if l = k then (1 : ℝ) else 0)) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x) := by
    intro k
    rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl]; ring)
      (fun hm => (hm (Finset.mem_univ k)).elim)]
    simp
  conv_rhs =>
    rw [show
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x))) =
        (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
        + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
              chartCoeff (I := I) x W l x))
      from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcoll1 k, mul_add]]
    rw [show
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x))) =
        (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
        + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
              chartCoeff (I := I) x W l x))
      from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcoll2 k, mul_add]]
  rw [show
    (∑ k : Fin (Module.finrank ℝ E),
      chartCoeff (I := I) x W k x *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (Coordinates.chartGramOnE (I := I) g x i j) (extChartAt I x x))
    = (∑ k, chartCoeff (I := I) x W k x *
      (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
          Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x)))
      + (∑ k, chartCoeff (I := I) x W k x *
      (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
          Coordinates.chartGramOnE (I := I) g x l i (extChartAt I x x))) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hmc k, mul_add]]
  have hreshape_H1 :
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x W k x *
          (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
              Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x))) =
      (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
        (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
            chartCoeff (I := I) x W l x)) := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) x W k x *
            (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
                Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x))) =
        ∑ k, ∑ l,
          chartCoeff (I := I) x W k x *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
            Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x) from
      Finset.sum_congr rfl (fun k _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hgram l j]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) x W k x *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x k i l (extChartAt I x x) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x l j) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x l j *
          ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g x i k l (extChartAt I x x) *
            chartCoeff (I := I) x W k x from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [ChartBridge.chartChristoffel_symm (I := I) g x k i l (extChartAt I x x)]
        ring)]
  have hreshape_H2 :
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x W k x *
          (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
              Coordinates.chartGramOnE (I := I) g x l i (extChartAt I x x))) =
      (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
        (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
            chartCoeff (I := I) x W l x)) := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) x W k x *
            (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
                Coordinates.chartGramOnE (I := I) g x l i (extChartAt I x x))) =
        ∑ k, ∑ l,
          chartCoeff (I := I) x W k x *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
            Coordinates.chartGramOnE (I := I) g x l i (extChartAt I x x) from
      Finset.sum_congr rfl (fun k _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hgram l i]
    rw [show DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x l i =
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i l from by
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
      exact g.symm x _ _]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) x W k x *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x k j l (extChartAt I x x) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i l) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i l *
          ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g x j k l (extChartAt I x x) *
            chartCoeff (I := I) x W k x from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [ChartBridge.chartChristoffel_symm (I := I) g x k j l (extChartAt I x x)]
        ring)]
  rw [hreshape_H1, hreshape_H2]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem cartan_formula_for_lie_deriv_metric
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) g W x v w =
      g.inner x ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v) w
      + g.inner x v
          ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hx_source : x ∈ (extChartAt I x).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx_good
  rw [lieDerivMetric_apply (I := I) g W x v w]
  have hrepr : ∀ u : TangentSpace I x,
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x u) := by
    intro u
    change (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x u) = _
    rw [show DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x u = trivToE (I := I) x x u from
      congrFun ((trivializationAt E (TangentSpace I) x).coe_continuousLinearEquivAt_eq
        (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x)) u]
  rw [hrepr v, hrepr w, trivToE_self_apply (I := I) x v,
    trivToE_self_apply (I := I) x w]
  have hLDM_eq : ∀ (i j : Fin (Module.finrank ℝ E)),
      lieDerivMetricMatrix (I := I) g W i j x =
        chartLieDerivMetricMatrix (I := I) g W x i j x := fun i j => rfl
  rw [show
    (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j * lieDerivMetricMatrix (I := I) g W i j x) =
    (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      chartLieDerivMetricMatrix (I := I) g W x i j x)
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by rw [hLDM_eq]))]
  rw [show
    (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      chartLieDerivMetricMatrix (I := I) g W x i j x) =
    (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      ((∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                chartCoeff (I := I) x W l x)))
        + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                chartCoeff (I := I) x W l x)))))
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [cartan_formula_chart_algebra (I := I) g W i j x]))]
  have hcoll : ∀ (a : Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ E)),
      (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartCoeffOnE (I := I) x W k) (extChartAt I x x) *
          (if l = k then (1 : ℝ) else 0)) =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartCoeffOnE (I := I) x W k) (extChartAt I x x) := by
    intro a k
    rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl]; ring)
      (fun hm => (hm (Finset.mem_univ k)).elim)]
    simp
  rw [show
    (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      ((∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                chartCoeff (I := I) x W l x)))
        + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
              (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                chartCoeff (I := I) x W l x))))) =
    (∑ i, ∑ j, ∑ k,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
    + (∑ i, ∑ j, ∑ k, ∑ l,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
        ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
        chartCoeff (I := I) x W l x)
    + (∑ i, ∑ j, ∑ k,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
    + (∑ i, ∑ j, ∑ k, ∑ l,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
        ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
        chartCoeff (I := I) x W l x)
    from by
      rw [show
        (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          ((∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
              ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
                  (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
                + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x)))
            + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
              ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
                  (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
                + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x))))) =
        (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
            ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
                (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
              + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x))))
        + (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
            ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
                (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
              + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x))))
        from by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mul_add]]
      rw [show
        (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
            ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k)
                (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
              + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x)))) =
        (∑ i, ∑ j, ∑ k,
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
        + (∑ i, ∑ j, ∑ k, ∑ l,
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
            chartCoeff (I := I) x W l x)
        from by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hcoll i k]
          rw [show
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x)
                    + ∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                        chartCoeff (I := I) x W l x)) =
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x)
              + ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
                    ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x from by
            rw [mul_add, mul_add]
            congr 1
            · ring
            · rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun l _ => by ring)]]
      rw [show
        (∑ i, ∑ j, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
            ((∑ l, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k)
                (extChartAt I x x) * (if l = k then (1 : ℝ) else 0))
              + (∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                  chartCoeff (I := I) x W l x)))) =
        (∑ i, ∑ j, ∑ k,
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x))
        + (∑ i, ∑ j, ∑ k, ∑ l,
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
            chartCoeff (I := I) x W l x)
        from by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hcoll j k]
          rw [show
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x)
                    + ∑ l, ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                        chartCoeff (I := I) x W l x)) =
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x)
              + ∑ l : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
                    ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
                    chartCoeff (I := I) x W l x from by
            rw [mul_add, mul_add]
            congr 1
            · ring
            · rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun l _ => by ring)]]
      ring]
  have hRHS1 :
      g.inner x ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v) w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (trivToE (I := I) x x
                ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v))) i *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x w)) j *
            Coordinates.chartGramOnE (I := I) g x i j (extChartAt I x x) :=
    g_inner_eq_chart_sum (I := I) g x (x := x) hx_base hx_source
      ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v) w
  have hRHS2 :
      g.inner x v ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x v)) i *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (trivToE (I := I) x x
                ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w))) j *
            Coordinates.chartGramOnE (I := I) g x i j (extChartAt I x x) :=
    g_inner_eq_chart_sum (I := I) g x (x := x) hx_base hx_source v
      ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w)
  rw [hRHS1, hRHS2]
  have htrivId : ∀ u : TangentSpace I x, trivToE (I := I) x x u = u :=
    fun u => trivToE_self_apply (I := I) x u
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      Coordinates.chartGramOnE (I := I) g x a b (extChartAt I x x) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x a b := by
    intro a b
    unfold Coordinates.chartGramOnE
    rw [(extChartAt I x).left_inv hx_source]
  rw [show
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (trivToE (I := I) x x
              ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v))) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x w)) j *
          Coordinates.chartGramOnE (I := I) g x i j (extChartAt I x x)) =
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v)) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [htrivId _, htrivId w, hgram i j]))]
  rw [show
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x v)) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (trivToE (I := I) x x
              ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w))) j *
          Coordinates.chartGramOnE (I := I) g x i j (extChartAt I x x)) =
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w)) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [htrivId v, htrivId _, hgram i j]))]
  rw [show
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x v)) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
    (∑ i, ∑ j,
      ((∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i)
              (extChartAt I x x))
        + (∑ j' : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
                chartCoeff (I := I) x W k x)) *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [chart_christoffel_expansion_of_nabla_on_vf (I := I) g W x v i]))]
  rw [show
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        ((leviCivitaConnection (I := I) g) (W : ∀ x : M, TangentSpace I x) x w)) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j)
              (extChartAt I x x))
        + (∑ j' : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
                chartCoeff (I := I) x W k x)) *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [chart_christoffel_expansion_of_nabla_on_vf (I := I) g W x w j]))]
  rw [show
    (∑ i, ∑ j,
      ((∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i)
              (extChartAt I x x))
        + (∑ j' : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
                chartCoeff (I := I) x W k x)) *
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
    (∑ i, ∑ j, ∑ j',
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    + (∑ i, ∑ j, ∑ j', ∑ k,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
        ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
        chartCoeff (I := I) x W k x *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from by
      rw [show
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((∑ j' : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i)
                  (extChartAt I x x))
            + (∑ j' : Fin (Module.finrank ℝ E),
                ∑ k : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
                    ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
                    chartCoeff (I := I) x W k x)) *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
        ∑ i, ∑ j,
          ((∑ j', ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
          + (∑ j', ∑ k,
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
                chartCoeff (I := I) x W k x *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j))
        from Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [add_mul, add_mul]
          congr 1
          · rw [Finset.sum_mul, Finset.sum_mul]
          · rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            rw [Finset.sum_mul, Finset.sum_mul]))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]]
  rw [show
    (∑ i, ∑ j,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
      ((∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j)
              (extChartAt I x x))
        + (∑ j' : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
                chartCoeff (I := I) x W k x)) *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
    (∑ i, ∑ j, ∑ j',
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
        (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j) (extChartAt I x x)) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    + (∑ i, ∑ j, ∑ j', ∑ k,
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
        (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
          chartCoeff (I := I) x W k x) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
    from by
      rw [show
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          ((∑ j' : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j)
                  (extChartAt I x x))
            + (∑ j' : Fin (Module.finrank ℝ E),
                ∑ k : Fin (Module.finrank ℝ E),
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                    ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
                    chartCoeff (I := I) x W k x)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
        ∑ i, ∑ j,
          ((∑ j', ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
              (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j) (extChartAt I x x)) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j)
          + (∑ j', ∑ k,
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
                (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
                  chartCoeff (I := I) x W k x) *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j))
        from Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [mul_add, add_mul]
          congr 1
          · rw [Finset.mul_sum, Finset.sum_mul]
          · rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]]
  have hL1_eq_R1 :
      (∑ i, ∑ j, ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) x W k) (extChartAt I x x)) =
      (∑ i, ∑ j, ∑ j',
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) := by
    rw [show
      (∑ i, ∑ j, ∑ j',
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
      (∑ j', ∑ j, ∑ i,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) from by
      rw [show (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ∑ j' : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
          (∑ i, ∑ j', ∑ j,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W i) (extChartAt I x x) *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) from
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_comm]]
    refine Finset.sum_congr rfl (fun iL _ => Finset.sum_congr rfl
      (fun jL _ => Finset.sum_congr rfl (fun kL _ => by ring)))
  have hL3_eq_R3 :
      (∑ i, ∑ j, ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) x W k) (extChartAt I x x)) =
      (∑ i, ∑ j, ∑ j',
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j' (chartCoeffOnE (I := I) x W j) (extChartAt I x x)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) := by
    refine Finset.sum_congr rfl (fun iL _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun jL _ => Finset.sum_congr rfl (fun kL _ => by ring))
  have hL2_eq_R2 :
      (∑ i, ∑ j, ∑ k, ∑ l,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x k j *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x i l k (extChartAt I x x) *
          chartCoeff (I := I) x W l x) =
      (∑ i, ∑ j, ∑ j', ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
          chartCoeff (I := I) x W k x *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) := by
    rw [show
      (∑ i, ∑ j, ∑ j', ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
          chartCoeff (I := I) x W k x *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
      (∑ j', ∑ j, ∑ i, ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
          chartCoeff (I := I) x W k x *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) from by
      rw [show (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ∑ j' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
              ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
              chartCoeff (I := I) x W k x *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) =
          (∑ i, ∑ j', ∑ j, ∑ k,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j' *
              ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k i (extChartAt I x x) *
              chartCoeff (I := I) x W k x *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) from
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_comm]]
    refine Finset.sum_congr rfl (fun iL _ => Finset.sum_congr rfl
      (fun jL _ => Finset.sum_congr rfl (fun kL _ => Finset.sum_congr rfl
        (fun lL _ => by ring))))
  have hL4_eq_R4 :
      (∑ i, ∑ j, ∑ k, ∑ l,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i k *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x j l k (extChartAt I x x) *
          chartCoeff (I := I) x W l x) =
      (∑ i, ∑ j, ∑ j', ∑ k,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i *
          (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j' *
            ChartBridge.Christoffel.chartChristoffel (I := I) g x j' k j (extChartAt I x x) *
            chartCoeff (I := I) x W k x) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j) := by
    refine Finset.sum_congr rfl (fun iL _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun jL _ => Finset.sum_congr rfl
      (fun kL _ => Finset.sum_congr rfl (fun lL _ => by ring)))
  rw [hL1_eq_R1, hL2_eq_R2, hL3_eq_R3, hL4_eq_R4]
  ring



end DifferentialGeometry.Geometry.Metric.LieDerivative

end
