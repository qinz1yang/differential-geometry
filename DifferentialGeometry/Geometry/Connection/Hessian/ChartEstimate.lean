module

public import DifferentialGeometry.Geometry.Connection.Hessian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Connection.Trivial
public import DifferentialGeometry.Analysis.Calculus.CompactInnerProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_comp_extChartAt_symm {α x : M} (hx : x ∈ (chartAt H α).source)
    (hint : extChartAt I α x ∈ interior (extChartAt I α).target) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I α).symm) (extChartAt I α x) := by
  have h := ((contMDiffAt_iff_of_mem_source (I' := 𝓘(ℝ, ℝ)) (y := f x) hx
    (mem_chart_source ℝ (f x))).mp hf).2
  have hr : range I ∈ 𝓝 (extChartAt I α x) :=
    mem_of_superset (isOpen_interior.mem_nhds hint)
      (interior_subset.trans (extChartAt_target_subset_range α))
  simpa using h.contDiffAt hr

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_eq_of_eventuallyEq {x : M} {h₁ h₂ : M → ℝ} (hh : h₁ =ᶠ[𝓝 x] h₂) :
    mvfderiv I h₁ x = mvfderiv I h₂ x := by
  unfold mvfderiv
  rw [hh.mfderiv_eq, hh.eq_of_nhds]
  rfl

variable (I) in
def chartConstField (α : M) (w : E) : Π y : M, TangentSpace I y :=
  fun y => trivFromE I α y w

omit [FiniteDimensional ℝ E] in
theorem chartESectionRepr_chartConstField_eventuallyEq {α x : M}
    (hint : extChartAt I α x ∈ interior (extChartAt I α).target) (w : E) :
    (chartESectionRepr (I := I) α (chartConstField I α w) ∘ (extChartAt I α).symm)
      =ᶠ[𝓝 (extChartAt I α x)] fun _ => w := by
  filter_upwards [isOpen_interior.mem_nhds hint] with z hz
  have hzbase : (extChartAt I α).symm z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I α).map_target (interior_subset hz)
  change (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((extChartAt I α).symm z)
      ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm z) w) = w
  exact (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hzbase w

omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_chartConstField {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (w : E) :
    MDiffAt (T% (chartConstField I α w)) x := by
  rw [mdifferentiableAt_section_iff_chartE_fderiv I α _
    (chartLeviCivitaGoodSet_mem_chartAt_source hx) (chartLeviCivitaGoodSet_mem_baseSet hx)
    (chartLeviCivitaGoodSet_extChartAt_mem_interior hx)]
  exact (differentiableAt_const w).congr_of_eventuallyEq
    (chartESectionRepr_chartConstField_eventuallyEq
      (chartLeviCivitaGoodSet_extChartAt_mem_interior hx) w)

theorem leviCivita_chartConstField [T2Space M] (g : SmoothRiemannianMetric I M) {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (w : E) (X : TangentSpace I x) :
    (leviCivitaConnection g) (chartConstField I α w) x X =
      trivFromE I α x (christoffelCorrection g α x w X) := by
  have hLC_chart := leviCivitaConnection_chart_apply g α hx (mdifferentiableAt_chartConstField hx w) X
  have hconst : chartESectionRepr (I := I) α (chartConstField I α w) x = w := by
    change (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x
      ((trivializationAt E (TangentSpace I) α).symmL ℝ x w) = w
    exact (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL
      (chartLeviCivitaGoodSet_mem_baseSet hx) w
  rw [hLC_chart,
    chartLeviCivita_apply g α _ hx X,
    (chartESectionRepr_chartConstField_eventuallyEq
      (chartLeviCivitaGoodSet_extChartAt_mem_interior hx) w).fderiv_eq,
    hconst]
  simp

theorem hessian_chartConstField [T2Space M] (g : SmoothRiemannianMetric I M) {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (X : TangentSpace I x) (w : E) :
    (CovariantDerivative.trivial I M ℝ).hessian (leviCivitaConnection g) f x X (chartConstField I α w x) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I α).symm)) (extChartAt I α x) (trivToE I α x X) w -
        fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
          (christoffelCorrection g α x w X) := by
  set ψ := extChartAt I α with hψ
  set F : E → ℝ := f ∘ ψ.symm with hF
  have hsrc := chartLeviCivitaGoodSet_mem_chartAt_source hx
  have hint := chartLeviCivitaGoodSet_extChartAt_mem_interior hx
  have hbase := chartLeviCivitaGoodSet_mem_baseSet hx
  have hFc : ContDiffAt ℝ 2 F (ψ x) := contDiffAt_comp_extChartAt_symm hsrc hint hf
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (ψ x) :=
    (hFc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hf
  rw [(CovariantDerivative.trivial I M ℝ).hessian_apply_of_contMDiffAt inferInstance
    (leviCivitaConnection g) hσ (mdifferentiableAt_chartConstField hx w) X]
  simp only [CovariantDerivative.trivial_apply]
  have hfd : MDiffAt f x := hf.mdifferentiableAt (by norm_num)
  rw [leviCivita_chartConstField g hx w X, mfderiv_scalar_eq_chart_fderiv I α f hsrc hint hfd,
    (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hbase]
  congr 1
  set G : E → ℝ := fun z => fderiv ℝ F z w with hG
  have hGd : DifferentiableAt ℝ G (ψ x) := hdF.clm_apply (differentiableAt_const w)
  have hFev : ∀ᶠ y in 𝓝 x, y ∈ chartLeviCivitaGoodSet (I := I) α ∧
      DifferentiableAt ℝ F (ψ y) := by
    have h1 : ∀ᶠ z in 𝓝 (ψ x), ContDiffAt ℝ 2 F z := hFc.eventually (by decide)
    have h2 := (continuousAt_extChartAt' (I := I)
      (by rw [extChartAt_source]; exact hsrc)).tendsto.eventually h1
    filter_upwards [(chartLeviCivitaGoodSet_isOpen α).mem_nhds hx, h2] with y hy1 hy2
    exact ⟨hy1, hy2.differentiableAt (by norm_num)⟩
  have hev : (fun y => mvfderiv I f y (chartConstField I α w y)) =ᶠ[𝓝 x] G ∘ ψ := by
    filter_upwards [hFev] with y ⟨hyg, hyd⟩
    have hysrc := chartLeviCivitaGoodSet_mem_chartAt_source hyg
    have hfy : MDiffAt f y := by
      have hloc : (F ∘ ψ) =ᶠ[𝓝 y] f := by
        filter_upwards [extChartAt_source_mem_nhds' (I := I)
          (by rw [extChartAt_source]; exact hysrc)] with y' hy'
        change f (ψ.symm (ψ y')) = f y'
        rw [ψ.left_inv hy']
      exact (hyd.mdifferentiableAt.comp y
        (mdifferentiableAt_extChartAt hysrc)).congr_of_eventuallyEq hloc.symm
    change mvfderiv I f y (trivFromE I α y w) = G (ψ y)
    rw [mfderiv_scalar_eq_chart_fderiv I α f hysrc
      (chartLeviCivitaGoodSet_extChartAt_mem_interior hyg) hfy,
      (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) (chartLeviCivitaGoodSet_mem_baseSet hyg)]
  have hcongr : mvfderiv I (fun y => mvfderiv I f y (chartConstField I α w y)) x =
      mvfderiv I (G ∘ ψ) x := mvfderiv_eq_of_eventuallyEq hev
  have hGψ : MDiffAt (G ∘ ψ) x :=
    hGd.mdifferentiableAt.comp x (mdifferentiableAt_extChartAt hsrc)
  have hback : (G ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 (ψ x)] G := by
    filter_upwards [isOpen_interior.mem_nhds hint] with z hz
    change G (ψ (ψ.symm z)) = G z
    rw [ψ.right_inv (interior_subset hz)]
  rw [hcongr, mfderiv_scalar_eq_chart_fderiv I α (G ∘ ψ) hsrc hint hGψ, hback.fderiv_eq,
    hG, fderiv_clm_apply hdF (differentiableAt_const w)]
  simp

def christoffelBound (g : SmoothRiemannianMetric I M) (α : M) (z : E) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖ *
    ‖((chartModelBasis E).coord j).toContinuousLinearMap‖ *
      |DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k z| *
        ‖chartModelBasis E k‖

theorem christoffelBound_nonneg (g : SmoothRiemannianMetric I M) (α : M) (z : E) :
    0 ≤ christoffelBound g α z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    positivity

theorem continuousOn_christoffelBound (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn (christoffelBound g α) (interior (extChartAt I α).target) := by
  unfold christoffelBound
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun k _ => ?_
  exact (continuousOn_const.mul
    (DifferentialGeometry.Geometry.Operator.chartChristoffel_contDiffOn_interior g α i j
      k).continuousOn.abs).mul continuousOn_const

omit [IsManifold I ∞ M] in
theorem abs_chartModelBasis_repr_le (a : E) (i : Fin (Module.finrank ℝ E)) :
    |(chartModelBasis E).repr a i| ≤
      ‖((chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖a‖ := by
  have h := (((chartModelBasis E).coord i).toContinuousLinearMap).le_opNorm a
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Real.norm_eq_abs] at h
  exact h

theorem norm_christoffelCorrection_le (g : SmoothRiemannianMetric I M) (α x : M) (w : E)
    (X : TangentSpace I x) :
    ‖christoffelCorrection g α x w X‖ ≤
      christoffelBound g α (extChartAt I α x) * ‖trivToE I α x X‖ * ‖w‖ := by
  rw [christoffelCorrection_apply]
  set a := trivToE I α x X
  calc _ ≤ ∑ i, ∑ j, ∑ k, ‖((chartModelBasis E).repr a i * (chartModelBasis E).repr w j *
          DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k
            (extChartAt I α x)) • chartModelBasis E k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ j, ∑ k, ‖((chartModelBasis E).coord i).toContinuousLinearMap‖ *
          ‖((chartModelBasis E).coord j).toContinuousLinearMap‖ *
            |DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k
              (extChartAt I α x)| * ‖chartModelBasis E k‖ * ‖a‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := abs_chartModelBasis_repr_le a i
        have h2 := abs_chartModelBasis_repr_le w j
        have h3 := abs_nonneg (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k
          (extChartAt I α x))
        have h4 := norm_nonneg (chartModelBasis E k)
        have h5 := abs_nonneg ((chartModelBasis E).repr a i)
        have h6 := abs_nonneg ((chartModelBasis E).repr w j)
        calc |(chartModelBasis E).repr a i| * |(chartModelBasis E).repr w j| *
              |DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k
                (extChartAt I α x)| * ‖chartModelBasis E k‖
            ≤ (‖((chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖a‖) *
                (‖((chartModelBasis E).coord j).toContinuousLinearMap‖ * ‖w‖) *
                |DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel g α i j k
                  (extChartAt I α x)| * ‖chartModelBasis E k‖ := by gcongr
          _ = _ := by ring
    _ = _ := by simp only [christoffelBound, Finset.sum_mul]

theorem abs_hessian_le_chart [T2Space M] (g : SmoothRiemannianMetric I M) {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (X Y : TangentSpace I x) :
    |(CovariantDerivative.trivial I M ℝ).hessian (leviCivitaConnection g) f x X Y| ≤
      (‖fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I α).symm)) (extChartAt I α x)‖ +
        ‖fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)‖ *
          christoffelBound g α (extChartAt I α x)) *
        ‖trivToE I α x X‖ * ‖trivToE I α x Y‖ := by
  have hY : Y = chartConstField I α (trivToE I α x Y) x :=
    ((trivializationAt E (TangentSpace (I)) (α)).symmL_continuousLinearMapAt (R := ℝ) (chartLeviCivitaGoodSet_mem_baseSet hx) Y).symm
  conv_lhs => rw [hY]
  rw [hessian_chartConstField g hx hf X]
  set D2 := fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I α).symm)) (extChartAt I α x)
  set D1 := fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
  set a := trivToE I α x X
  set b := trivToE I α x Y
  set CΓ := christoffelBound g α (extChartAt I α x)
  have h1 : |D2 a b| ≤ ‖D2‖ * ‖a‖ * ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact ((D2 a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (D2.le_opNorm a)
      (norm_nonneg b))
  have h2 : |D1 (christoffelCorrection g α x b X)| ≤ ‖D1‖ * (CΓ * ‖a‖ * ‖b‖) := by
    rw [← Real.norm_eq_abs]
    exact (D1.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_christoffelCorrection_le g α x b X) (norm_nonneg D1))
  calc |D2 a b - D1 (christoffelCorrection g α x b X)|
      ≤ |D2 a b| + |D1 (christoffelCorrection g α x b X)| := abs_sub _ _
    _ ≤ ‖D2‖ * ‖a‖ * ‖b‖ + ‖D1‖ * (CΓ * ‖a‖ * ‖b‖) := add_le_add h1 h2
    _ = (‖D2‖ + ‖D1‖ * CΓ) * ‖a‖ * ‖b‖ := by ring

omit [FiniteDimensional ℝ E] in
theorem abs_mvfderiv_le_chart {α x : M} (hx : x ∈ (chartAt H α).source)
    (hint : extChartAt I α x ∈ interior (extChartAt I α).target) {f : M → ℝ}
    (hf : MDiffAt f x) (X : TangentSpace I x) :
    |mvfderiv I f x X| ≤
      ‖fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)‖ * ‖trivToE I α x X‖ := by
  rw [mfderiv_scalar_eq_chart_fderiv I α f hx hint hf, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

theorem exists_norm_trivToE_le_sqrt_inner (g : SmoothRiemannianMetric I M) (α : M) {S : Set M}
    (hS : IsCompact S) (hSb : S ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, ∀ X : TangentSpace I y,
      ‖trivToE I α y X‖ ≤ C * Real.sqrt (g.inner y X X) := by
  classical
  let b := chartModelBasis E
  let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α y
  let A : M → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          LinearMap.toContinuousLinearMap ((Matrix.toBilin b (G y)) v)
        map_add' := by
          intro v w
          ext z
          simp
        map_smul' := by
          intro c v
          ext z
          simp }
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    TangentBundle.trivializationAt_baseSet α
  have hSb' : S ⊆ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hbase]
    exact hSb
  have hAapply : ∀ y v w, A y v w =
      ∑ i, ∑ j, b.repr v i * G y i j * b.repr w j := by
    intro y v w
    simp [A, Matrix.toBilin_apply]
  have hGc : ∀ i j, ContinuousOn (fun y => G y i j) S := by
    intro i j
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn g α i
      j).continuousOn.mono hSb'
  have hAc : ContinuousOn A S := by
    rw [continuousOn_clm_apply]
    intro v
    rw [continuousOn_clm_apply]
    intro w
    simp_rw [hAapply]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (continuousOn_const.mul (hGc i j)).mul continuousOn_const
  have hApos : ∀ y ∈ S, ∀ v : E, v ≠ 0 → 0 < A y v v := by
    intro y hy v hv
    have hc : (b.repr v : Fin (Module.finrank ℝ E) → ℝ) ≠ 0 :=
      fun h => hv (b.repr.injective (by simpa using h))
    have hQ : star (b.repr v) ⬝ᵥ (G y *ᵥ b.repr v) =
        ∑ i, ∑ j, b.repr v i * G y i j * b.repr v j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hAapply]
    rw [← hQ]
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef g α (hSb' hy)).dotProduct_mulVec_pos hc
  have hAeval : ∀ y ∈ S, ∀ X : TangentSpace I y,
      A y (trivToE I α y X) (trivToE I α y X) = g.inner y X X := by
    intro y hy X
    have hQ : star (b.repr (trivToE I α y X)) ⬝ᵥ
        (G y *ᵥ b.repr (trivToE I α y X)) =
        ∑ i, ∑ j, b.repr (trivToE I α y X) i * G y i j *
          b.repr (trivToE I α y X) j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum : ∑ i, b.repr (trivToE I α y X) i • b i = trivToE I α y X :=
      b.sum_equivFun (trivToE I α y X)
    have hbasis : ∑ i, b.repr (trivToE I α y X) i •
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber α i y =
        trivFromE I α y (trivToE I α y X) := by
      calc
        ∑ i, b.repr (trivToE I α y X) i •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber α i y =
            trivFromE I α y (∑ i, b.repr (trivToE I α y X) i • b i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          rfl
        _ = trivFromE I α y (trivToE I α y X) := by rw [hsum]
    rw [hAapply]
    rw [← hQ, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec,
      hbasis, (trivializationAt E (TangentSpace (I)) (α)).symmL_continuousLinearMapAt (R := ℝ) (hSb' hy)]
  obtain ⟨C, hC0, hC⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_norm_le_const_mul_sqrt_inner_of_isCompact
      hS A hAc hApos
  refine ⟨C, hC0, fun y hy X => ?_⟩
  have h := hC y hy (trivToE I α y X)
  rwa [hAeval y hy X] at h

end DifferentialGeometry.Geometry.Connection
