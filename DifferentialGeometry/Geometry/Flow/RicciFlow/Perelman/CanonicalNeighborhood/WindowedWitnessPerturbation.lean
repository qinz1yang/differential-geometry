module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessLocalTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessOpennessPreparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessOriginalError
public import DifferentialGeometry.Geometry.Metric.Convergence.StrictJetBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.BackgroundJetComparison
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem mapCInf_add_on_open {V : Set E} (hV : IsOpen V)
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ}
    (hf : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V f f₀) (hg : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V g g₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) V) (hf₀c : ContDiffOn ℝ ∞ f₀ V)
    (hgc : ∀ n, ContDiffOn ℝ ∞ (g n) V) (hg₀c : ContDiffOn ℝ ∞ g₀ V) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V (fun n y => f n y + g n y) (fun y => f₀ y + g₀ y) :=
  DifferentialGeometry.Analysis.Calculus.MapConvergence.add_on_open hV hf hg hfc hf₀c hgc hg₀c

end Calculus

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold.Background

section PullbackAmbient

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

end PullbackAmbient

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance



section Pullback

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem pullback_tower_chart_eq {D : Analysis.TimeInterval.RealTimeInterval}
    (X : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hX : IsSolutionOn X D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (U : TopologicalSpace.Opens N)
    [SigmaCompactSpace U] (hU : (U : Set N) ⊆ Phi.source)
    (A : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2)
    (hzero : ∀ t, ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      A 0 t x v = (X.metric t).inner (Phi x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 1)))
    (hA : ∀ q t, t ∈ Icc c b → ∀ x ∈ U,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) (Icc c b) t)
    (p : U) (q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
    {τ : ℝ} (hτ : τ ∈ Icc c b) {z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hz : z ∈ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target) :
    (iteratedDerivWithin q (fun s => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField
      ((solutionOnPullback (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen
        X
        ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩)
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU)).metric s)
        ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm z)) (Icc c b) τ)
        (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm z)) =
      A q τ ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (p : N)).symm z)
        (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (p : N) (slots j)
          ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (p : N)).symm z)) := by
  let D' := Analysis.TimeInterval.RealTimeInterval.closed a b (hac.trans hcb).le
  let W : TopologicalSpace.Opens M := ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩
  let e := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  let T := solutionOnPullback (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen X W) e
  have hT : IsSolutionOn T D' := isSolutionOn_pullback _ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen _
    (isSolutionOn_timeRestrict (D' := D') hX hslab hreg) W) e
  obtain ⟨C, hC0, hC⟩ := exists_closedWindow_metric_time_fields T hT hac hcb
    (fun _ hs => hs) (fun _ hs => hs)
  let x : U := (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm z
  have hxchart : (x : N) ∈ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (p : N)).source := by
    have hxlocal := (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).map_target hz
    rw [extChartAt_source_eq_chartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hxlocal
    exact hxlocal
  have hxcoe : (x : N) = (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (p : N)).symm z :=
    Geometry.Metric.extChartAt_subtype_symm_eq U p hz
  let vU : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x := fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p (slots j) x
  let v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (x : N) :=
    fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (p : N) (slots j) (x : N)
  have hvv : ∀ j, vU j = v j := fun j =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hxchart (slots j)
  rw [← (hC q τ hτ x).1]
  rw [← hxcoe]
  have heq : (fun k s => C k s x vU) q τ = (fun k s => A k s (x : N) v) q τ :=
    (DifferentialGeometry.Analysis.derivWithin_tower_eq
      (fun k s => C k s x vU) (fun k s => A k s (x : N) v)
      (fun k s hs =>
        (((tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) (x := x) vU).hasFDerivAt
          |>.comp_hasDerivWithinAt s (hC k s hs x).2).derivWithin
            (uniqueDiffOn_Icc hcb s hs)).symm)
      (fun k s hs =>
        (((tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (x := (x : N)) v).hasFDerivAt
          |>.comp_hasDerivWithinAt s (hA k s hs x x.property)).derivWithin
            (uniqueDiffOn_Icc hcb s hs)).symm)
      (fun s _ => by
        change C 0 s x vU = A 0 s (x : N) v
        rw [hC0 s, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, hzero s x x.property v]
        change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((X.metric s).restrictOpen W) e).inner x
          (vU 0) (vU 1) = _
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
        rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x (vU 0),
          DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x (vU 1),
          hvv 0, hvv 1]
        rfl) q) hτ
  exact heq

theorem uniform_pullback_time_tower_chart_jets_of_metric_convergence {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS₀ : IsSolutionOn S₀ D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (U : TopologicalSpace.Opens N)
    (hU : (U : Set N) ⊆ Phi.source)
    (A : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2)
    (A' : ℕ → ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2)
    (hzero : ∀ t, ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      A 0 t x v = (S₀.metric t).inner (Phi x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 1)))
    (hA : ∀ q t, t ∈ Icc c b → ∀ x ∈ U,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) (Icc c b) t)
    (hzero' : ∀ n t, ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      A' n 0 t x v = ((S n).metric t).inner (Phi x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 1)))
    (hA' : ∀ n q t, t ∈ Icc c b → ∀ x ∈ U,
      HasDerivWithinAt (fun s => A' n q s x) (A' n (q + 1) t x) (Icc c b) t)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ τ ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r ((S n).metric τ) (S₀.metric τ) R < e)
    (y : N) (hy : y ∈ U) (q : ℕ) :
    ∃ V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, IsOpen V ∧ extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y y ∈ V ∧
      V ⊆ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).target ∧ ∀ slots : Fin 2 → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      ∀ Q : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, IsCompact Q → Q ⊆ V → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ τ ∈ Icc c b, ∀ z ∈ Q,
        ‖iteratedFDeriv ℝ r (fun w => (A' n q τ - A q τ) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w)
          (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w))) z‖
          ≤ ε := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let D' := Analysis.TimeInterval.RealTimeInterval.closed a b (hac.trans hcb).le
  let W : TopologicalSpace.Opens M := ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.isOpen)
  let e := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  let T (X : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) :=
    solutionOnPullback (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen X W) e
  have hT (X : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hX : IsSolutionOn X D) : IsSolutionOn (T X) D' :=
    isSolutionOn_pullback _ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen _
      (isSolutionOn_timeRestrict (D' := D') hX hslab hreg) W) e
  let RU := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (R.restrictOpen W) e
  have hconvU : ∀ K : Set U, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ τ ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r ((T (S n)).metric τ) ((T S₀).metric τ) RU < ε := by
    intro K hK r ε hε
    obtain ⟨N₀, hN₀⟩ := hconv (Subtype.val '' (e '' K))
      ((hK.image e.continuous).image continuous_subtype_val) r ε hε
    refine ⟨N₀, fun n hn τ hτ => ?_⟩
    change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (((S n).metric τ).restrictOpen W) e)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((S₀.metric τ).restrictOpen W) e) RU < ε
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNormSupOn_pullback_image, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen]
    exact hN₀ n hn τ hτ
  let p : U := ⟨y, hy⟩
  have hpy : extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y y = extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p p := rfl
  refine ⟨(extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target, isOpen_extChartAt_target p, ?_,
    DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset U p, ?_⟩
  · rw [hpy]
    exact mem_extChartAt_target p
  intro slots Q hQ hQV r ε hε
  obtain ⟨N₀, hN₀⟩ := uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
    (fun n => T (S n)) (fun n => hT (S n) (hS n)) (T S₀) (hT S₀ hS₀) hac hcb rfl
    (fun _ hs => hs) isCompact_Icc Subset.rfl p (isOpen_extChartAt_target p) Subset.rfl RU
    hconvU hQ hQV r q slots ε hε
  refine ⟨N₀, fun n hn τ hτ w hw => ?_⟩
  have hwV : w ∈ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target := hQV hw
  have hwN : w ∈ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).target := DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset U p hwV
  let F (B : Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2) (w' : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : ℝ :=
    B ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w')
      (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w'))
  have hFc (B : Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2) :
      ContDiffAt ℝ r (F B) w :=
    ((Tensor.tensor_field_chart_components_contDiffOn B y Subset.rfl slots).contDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hwN)).of_le (by exact_mod_cast le_top)
  have hsplit : (fun w' => (A' n q τ - A q τ) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w')
      (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y).symm w'))) =
      F (A' n q τ) - F (A q τ) := by
    funext w'
    simp only [F, ContMDiffSection.coe_sub, Pi.sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply]
  have hlocal (X : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hX : IsSolutionOn X D)
      (B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2)
      (hB0 : ∀ t, ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        B 0 t x v = (X.metric t).inner (Phi x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x (v 1)))
      (hB : ∀ q t, t ∈ Icc c b → ∀ x ∈ U,
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c b) t) :
      iteratedFDeriv ℝ r (F (B q τ)) w = iteratedFDeriv ℝ r (fun w' =>
        (iteratedDerivWithin q (fun s => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((T X).metric s)
          ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm w')) (Icc c b) τ)
          (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm w'))) w := by
    have hev : F (B q τ) =ᶠ[𝓝 w] fun w' =>
        (iteratedDerivWithin q (fun s => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((T X).metric s)
          ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm w')) (Icc c b) τ)
          (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p (slots j) ((extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).symm w')) := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hwV] with w' hw'
      exact (pullback_tower_chart_eq X hX hac hcb hslab hreg Phi U hU B hB0 hB p q slots hτ
        hw').symm
    exact (hev.iteratedFDeriv ℝ r).eq_of_nhds
  rw [hsplit, iteratedFDeriv_sub_apply (hFc _) (hFc _),
    hlocal (S n) (hS n) (A' n) (hzero' n) (hA' n), hlocal S₀ hS₀ A hzero hA]
  exact hN₀ n hn τ hτ w hw

end Pullback

section Recenter

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.exists_recentered_strict_of_flow_time_towers
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (z : W.model.M) (t' : ℝ)
    (hc : 0 < W.model.S.scalar 0 z) (hQ : 0 < S'.scalar t' (W.embedding z))
    (ht' : t' ∈ D.carrier)
    (hwindow : Icc (t' - (eps * S'.scalar t' (W.embedding z))⁻¹) t' ⊆ D.carrier)
    (U : Set W.model.M) (hU : U ⊆ W.embedding.source)
    (hbuffer : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z
      (modelRadius eps + 1) ⊆ W.embedding.source)
    (hcompare : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z
      (modelRadius eps) ⊆ U)
    (A B : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W.model.M) (n := ∞) 2)
    (hA₀ : ∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      A 0 s y v = (S'.metric s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)))
    (hB₀ : ∀ s, B 0 s = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (W.model.S.metric s))
    (J L : Set ℝ)
    (hA : ∀ q s, s ∈ J → ∀ y,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ L → ∀ y,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) L s)
    (hsourceMap : MapsTo (parabolicTime t' (S'.scalar t' (W.embedding z)))
      (Icc (-modelDepth eps) 0) J)
    (hmodelMap : MapsTo (parabolicTime 0 (W.model.S.scalar 0 z)) (Icc (-modelDepth eps) 0) L)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower A t' (S'.scalar t' (W.embedding z)) b s -
            DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z) b s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s) y < eps) :
    ∃ W' : WindowedModelWitness eps kappa S' D (W.embedding z) t',
      (∀ (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M),
        (∀ y ∈ W.embedding.source, ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
          PreservesTangentOrientationAt oN o W.embedding y hf) →
        ∃ oN' : TangentOrientationSection W'.model.M, ∀ y ∈ W'.embedding.source,
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W'.embedding y),
            PreservesTangentOrientationAt oN' o W'.embedding y hf) ∧
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint
            (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let P := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
    W.model_ancient.regular_eq 0 (W.model.S.scalar 0 z) hc
    (by change (0 : ℝ) ≤ 0; exact le_rfl) z
  have hP : IsAncientKappaSolution kappa P :=
    isAncientKappaSolution_curvatureNormalizedFlow W.model W.model_ancient
      0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  have hPbase : PointedFlowScalarAtBase P 1 :=
    curvatureNormalizedFlow_scalar_base W.model W.model_ancient.carrier_eq
      W.model_ancient.regular_eq 0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  let h := rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc
  let g := rescaledMetric S' t' (S'.scalar t' (W.embedding z)) hQ
  let A' := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower A t' (S'.scalar t' (W.embedding z))
  let B' := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z)
  let V := riemannianClosedBallOf (h 0) z (modelRadius eps)
  have hVU : V ⊆ U := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hcompare
  have hbuff : riemannianClosedBallOf (h 0) z (modelRadius eps + 1) ⊆ W.embedding.source := by
    simpa only [h, rescaledMetric, parabolicTime_zero] using hbuffer
  have hA'₀ (s : ℝ) (y : W.model.M) (hy : y ∈ V) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      A' 0 s y v = (g s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)) := by
    simp only [A', DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul, hA₀ _ y (hVU hy) v,
      g, rescaledMetric, scaleMetric_inner]
  have hB'₀ (s : ℝ) (y : W.model.M) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      B' 0 s y v = (h s).inner y (v 0) (v 1) := by
    simp only [B', DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul, hB₀, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply,
      h, rescaledMetric, scaleMetric_inner]
  have hA' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => A' q r y) (A' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower A t' _ hsourceMap hA q s hs y
  have hB' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => B' q r y) (B' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower B 0 _ hmodelMap hB q s hs y
  have hbound (a b : ℕ) (hab : a + 2 * b ≤ modelOrder eps)
      (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) (hy : y ∈ V) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (A' b s - B' b s) (h s) (h s) y ≤ eps := by
    have hy' : y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps) := by
      simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
    exact (hstrict a b hab s hs y hy').le
  let C := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricComparisonOnOfGenuineTimeTowers h g W.embedding V (Icc (-modelDepth eps) 0)
    (uniqueDiffOn_Icc (neg_lt_zero.mpr (inv_pos.mpr W.eps_pos))) (modelOrder eps) eps
    A' B' hA'₀ hB'₀ (fun q s hs y _hy => hA' q s hs y)
    (fun q s hs y _hy => hB' q s hs y) hbound
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (P.atTime 0) (hP.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have htime : (0 : ℝ) ∈ Icc (-modelDepth eps) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  obtain ⟨eta, heta, hcapture⟩ := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_source_capture_reserve h g
    W.embedding z htime W.eps_pos W.eps_lt_one C
    (RiemannianMetricComplete.closedEBall_isCompact hcomplete z (modelRadius eps)) (hVU.trans hU)
  let W' : WindowedModelWitness eps kappa S' D (W.embedding z) t' := {
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    time_mem := ht'
    scalar_pos := hQ
    window_mem := hwindow
    model := P
    model_ancient := hP
    model_scalar_base := hPbase
    embedding := W.embedding
    buffered_ball := hbuff
    base_map := rfl
    comparison := C
    source_capture := by
      intro q hq
      have hq' : q ∈ riemannianClosedBallOf (g 0) (W.embedding z)
          (modelRadius eps - 1 + eta) := by
        change riemannianEDistOf (g 0) (W.embedding z) q ≤
          ENNReal.ofReal (modelRadius eps - 1 + eta)
        exact (le_of_lt hq).trans (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨y, hy, hyq⟩ := hcapture hq'
      exact ⟨y, hU (hVU hy), hyq⟩ }
  refine ⟨W', fun o oN hO => ⟨oN, hO⟩, ?_⟩
  intro a b hab s hs y hy
  change y ∈ V at hy
  have hy' : y ∈ riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps) := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
  exact hstrict a b hab s hs y hy'

end Recenter

section Perturbation

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem WindowedModelWitness.eventually_strict_of_tendsto_flows
    {S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS₀ : IsSolutionOn S₀ D)
    {S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : ∀ n, IsSolutionOn (S n) D)
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S₀ D x t)
    (hwindow : Icc (t - (eps * S₀.scalar t x)⁻¹) t ⊆ D.regular)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < eps)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n).metric τ) (S₀.metric τ) R < e)
    {x' : ℕ → M} (hx' : Tendsto x' atTop (𝓝 x))
    (hscalar : Tendsto (fun n => (S n).scalar t (x' n)) atTop (𝓝 (S₀.scalar t x))) :
    ∀ᶠ n in atTop, Icc (t - (eps * (S n).scalar t (x' n))⁻¹) t ⊆ D.regular ∧
      ∃ W' : WindowedModelWitness eps kappa (S n) D (x' n) t,
        (∀ (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M),
          (∀ y ∈ W.embedding.source, ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
            PreservesTangentOrientationAt oN o W.embedding y hf) →
          ∃ oN' : TangentOrientationSection W'.model.M, ∀ y ∈ W'.embedding.source,
            ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W'.embedding y),
              PreservesTangentOrientationAt oN' o W'.embedding y hf) ∧
        ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
          ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint
              (modelRadius eps),
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
              (W'.model.S.metric s) (W'.model.S.metric s) y < eps := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  obtain ⟨a, c, b, hac, hclo, htb, hslab, hreg⟩ := W.exists_common_source_slab hwindow
  have hback : t - (eps * S₀.scalar t x)⁻¹ < t :=
    sub_lt_self _ (inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos))
  have hcb : c < b := (hclo.trans hback).trans htb
  have hdepth : 0 < modelDepth eps := inv_pos.mpr W.eps_pos
  have hR : 0 < modelRadius eps := inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos)
  let L := Icc (-2 * modelDepth eps - 1) 0
  let K := riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
    (modelRadius eps + 1)
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hK : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact hcomplete _ _
  obtain ⟨chi, hchi, _hcompact, hchiOne, hsupp, _hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hK W.embedding.open_source
      W.buffered_ball
  obtain ⟨V, hV, hKV, hVone⟩ := mem_nhdsSet_iff_exists.mp hchiOne
  let U : TopologicalSpace.Opens W.model.M :=
    ⟨V ∩ W.embedding.source, hV.inter W.embedding.open_source⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  have hKU : K ⊆ U := fun y hy => ⟨hKV hy, W.buffered_ball hy⟩
  have hU : (U : Set W.model.M) ⊆ W.embedding.source := fun _ hy => hy.2
  have hOne (y : W.model.M) (hy : y ∈ U) : chi y = 1 := hVone hy.1
  obtain ⟨A, hA₀', _hAout, hA⟩ := exists_closedWindow_pullback_metric_time_tower S₀ hS₀
    hac hcb hslab hreg W.embedding chi hchi hsupp
  choose A' hA'₀' _hA'out hA' using fun n => exists_closedWindow_pullback_metric_time_tower
    (S n) (hS n) hac hcb hslab hreg W.embedding chi hchi hsupp
  have hA₀ (s : ℝ) (y : W.model.M) (hy : y ∈ U) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      A 0 s y v = (S₀.metric s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)) := by
    simpa only [hOne y hy, one_mul] using hA₀' s y (hU hy) v
  have hA'₀ (n : ℕ) (s : ℝ) (y : W.model.M) (hy : y ∈ U) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      A' n 0 s y v = ((S n).metric s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)) := by
    simpa only [hOne y hy, one_mul] using hA'₀' n s y (hU hy) v
  have hmodelSlab : Icc (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.carrier :=
    fun _ hr => hr.2
  have hmodelReg : Ioo (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.regular :=
    fun _ hr => hr.2
  obtain ⟨B, hB₀, hBd⟩ := exists_closedWindow_metric_time_fields W.model.S W.model.isSolution
    (a := -2 * modelDepth eps - 2) (c := -2 * modelDepth eps - 1) (b := 0)
    (by linarith) (by linarith) hmodelSlab hmodelReg
  have hB (q : ℕ) (s : ℝ) (hs : s ∈ L) (y : W.model.M) :
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) L s := (hBd q s hs y).2
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hx : x ∈ W.embedding.target := by
    simpa only [W.base_map] using W.embedding.map_source' hp
  have hinv : W.embedding.symm x = W.model.basepoint :=
    (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans
      (W.embedding.left_inv' hp)
  have hcone : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hmodelSub : Icc (-modelDepth eps) 0 ⊆ L := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hsourceMap₀ : MapsTo (parabolicTime t (S₀.scalar t x)) (Icc (-modelDepth eps) 0)
      (Icc c b) := by
    intro s hs
    have hQ₀ := W.scalar_pos
    have hl : t - (eps * S₀.scalar t x)⁻¹ ≤ parabolicTime t (S₀.scalar t x) s := by
      simpa only [parabolicTime, modelDepth, div_eq_mul_inv, mul_inv, neg_mul, sub_eq_add_neg,
        add_comm] using add_le_add_left (div_le_div_of_nonneg_right hs.1 hQ₀.le) t
    have hu : parabolicTime t (S₀.scalar t x) s ≤ t :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hQ₀.le)
    exact ⟨hclo.le.trans hl, hu.trans htb.le⟩
  have hsmallU : riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps) ⊆ U :=
    (riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans hKU
  have hOld := W.strict_original_error_of_time_towers A B U hsmallU
    (fun s y hy v => hA₀ s y hy v) hB₀ (Icc c b) L (fun q s hs y => hA q s hs y) hB
    hsourceMap₀ hmodelSub hstrict
  have hAreg := partial_pullback_time_tower_contDiffOn_closed S₀ hS₀ hac hcb hslab hreg
    W.embedding U hU A (fun s y hy v => hA₀ s y hy v) (fun q s hs y _hy => hA q s hs y)
  let F := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W.model.M
  have hBzero (s : ℝ) (y : W.model.M) (_hy : y ∈ U) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      B 0 s y v = (W.model.S.metric s).inner (F y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 1)) := by
    change B 0 s y v = (W.model.S.metric s).inner y
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : W.model.M → W.model.M) y (v 0))
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : W.model.M → W.model.M) y (v 1))
    simp only [hB₀, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  have hBreg := partial_pullback_time_tower_contDiffOn_closed W.model.S W.model.isSolution
    (a := -2 * modelDepth eps - 2) (c := -2 * modelDepth eps - 1) (b := 0)
    (by linarith) (by linarith) hmodelSlab hmodelReg F U (Set.subset_univ _) B hBzero
    (fun q s hs y _hy => hB q s hs y)
  have hscaleOne (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.model.M) :
      scaleMetric 1 zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner (fun y v w => by simp only [scaleMetric_inner, one_mul])
  let center (n : ℕ) := W.embedding.symm (x' n)
  let Q (n : ℕ) := (S n).scalar t (x' n)
  let C (n : ℕ) := W.model.S.scalar 0 (center n)
  have hcenterLim : Tendsto center atTop (𝓝 W.model.basepoint) := by
    have hh := (W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
      (W.embedding.open_target.mem_nhds hx)).tendsto.comp hx'
    rw [hinv] at hh
    exact hh
  have hscalarModel : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint :=
    (metricScalar_smooth (W.model.S.metric 0)).continuous.continuousAt
  have hClim : Tendsto C atTop (𝓝 (1 : ℝ)) := by
    have hh := hscalarModel.tendsto.comp hcenterLim
    rw [hcone] at hh
    exact hh
  have hLowLim : Tendsto (fun n => t - (eps * Q n)⁻¹) atTop
      (𝓝 (t - (eps * S₀.scalar t x)⁻¹)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hscalar).inv₀
      (mul_ne_zero W.eps_pos.ne' W.scalar_pos.ne'))
  have hBuff := DifferentialGeometry.Geometry.Metric.eventually_scaled_closedBall_subset (W.model.S.metric 0) hcomplete
    W.model.basepoint (show 0 ≤ modelRadius eps + 1 by linarith) W.embedding.open_source
    W.buffered_ball (fun z => W.model.S.scalar 0 z) hscalarModel hcone
  have hOldSmall : riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius eps) ⊆
      riemannianBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps + 1) := by
    intro y hy
    have hyR : riemannianEDistOf (W.model.S.metric 0) W.model.basepoint y ≤
        ENNReal.ofReal (modelRadius eps) := hy
    exact hyR.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hCmp := DifferentialGeometry.Geometry.Metric.eventually_scaled_closedBall_subset (W.model.S.metric 0) hcomplete
    W.model.basepoint hR.le (isOpen_lt (continuous_riemannianEDist (W.model.S.metric 0)
      W.model.basepoint) continuous_const) hOldSmall (fun z => W.model.S.scalar 0 z)
      hscalarModel hcone
  let Valid (n : ℕ) : Prop := x' n ∈ W.embedding.target ∧ ∃ hc : 0 < C n, 0 < Q n ∧
    riemannianClosedBallOf (scaleMetric (C n) hc (W.model.S.metric 0)) (center n)
      (modelRadius eps + 1) ⊆ W.embedding.source ∧
    riemannianClosedBallOf (scaleMetric (C n) hc (W.model.S.metric 0)) (center n)
      (modelRadius eps) ⊆ K ∧
    Icc (t - (eps * Q n)⁻¹) t ⊆ D.regular ∧
    MapsTo (parabolicTime t (Q n)) (Icc (-modelDepth eps) 0) (Icc c b) ∧
    MapsTo (parabolicTime 0 (C n)) (Icc (-modelDepth eps) 0) L
  have hvalid : ∀ᶠ n in atTop, Valid n := by
    filter_upwards [hx'.eventually (W.embedding.open_target.mem_nhds hx),
      hscalar.eventually (Ioi_mem_nhds W.scalar_pos), hLowLim.eventually (Ioi_mem_nhds hclo),
      hClim.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
      hcenterLim.eventually hBuff, hcenterLim.eventually hCmp] with n hxt hQpos hlo hcHalf hb hcb'
    obtain ⟨hc, hbuff⟩ := hb
    obtain ⟨_hc', hcmp⟩ := hcb'
    refine ⟨hxt, hc, hQpos, hbuff, ?_, ?_, ?_, ?_⟩
    · intro y hy
      change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint y ≤
        ENNReal.ofReal (modelRadius eps + 1)
      exact (hcmp hy).le
    · intro r hr
      exact hreg ⟨(hac.trans hlo).trans_le hr.1, hr.2.trans_lt htb⟩
    · intro s hs
      have hl : t - (eps * Q n)⁻¹ ≤ parabolicTime t (Q n) s := by
        simpa only [parabolicTime, modelDepth, div_eq_mul_inv, mul_inv, neg_mul, sub_eq_add_neg,
          add_comm] using add_le_add_left (div_le_div_of_nonneg_right hs.1 hQpos.le) t
      have hu : parabolicTime t (Q n) s ≤ t :=
        add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hQpos.le)
      exact ⟨hlo.le.trans hl, hu.trans htb.le⟩
    · intro s hs
      simp only [parabolicTime, zero_add]
      constructor
      · apply (le_div_iff₀ hc).mpr
        have hm := mul_le_mul_of_nonneg_left hcHalf.le
          (show 0 ≤ 2 * modelDepth eps + 1 by linarith)
        nlinarith [hs.1]
      · exact div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
  let Good (n : ℕ) : Prop := Icc (t - (eps * (S n).scalar t (x' n))⁻¹) t ⊆ D.regular ∧
    ∃ W' : WindowedModelWitness eps kappa (S n) D (x' n) t,
      (∀ (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M),
        (∀ y ∈ W.embedding.source, ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
          PreservesTangentOrientationAt oN o W.embedding y hf) →
        ∃ oN' : TangentOrientationSection W'.model.M, ∀ y ∈ W'.embedding.source,
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W'.embedding y),
            PreservesTangentOrientationAt oN' o W'.embedding y hf) ∧
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint
            (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps
  change ∀ᶠ n in atTop, Good n
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ Good n := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop (hfreq.and_eventually hvalid)
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  choose hxt hc hQ hbuff hcmp hwin hsrc hmod using fun k => (hbad k).2
  have hconvφ : ∀ K' : Set M, IsCompact K' → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ τ ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K' r ((S (φ k)).metric τ) (S₀.metric τ) R < e := by
    intro K' hK' r e he
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hconv K' hK' r e he)
    exact ⟨N₀, fun k hk τ hτ =>
      hN₀ (φ k) (hk.trans (hφ.id_le k)) τ (hslab ⟨hac.le.trans hτ.1, hτ.2⟩)⟩
  have hQφ : Tendsto (fun k => Q (φ k)) atTop (𝓝 (S₀.scalar t x)) := hscalar.comp hφtop
  have hCφ : Tendsto (fun k => C (φ k)) atTop (𝓝 1) := hClim.comp hφtop
  have hpair (i j : ℕ) (hij : i + 2 * j ≤ modelOrder eps) :
      ∀ᶠ k in atTop, ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (scaleMetric (C (φ k)) (hc k) (W.model.S.metric 0))
            (center (φ k)) (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith i
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower (A' (φ k)) t (Q (φ k)) j s -
              DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (C (φ k)) j s)
            (rescaledMetric W.model.S 0 (C (φ k)) (hc k) s)
            (rescaledMetric W.model.S 0 (C (φ k)) (hc k) s) y < eps := by
    have hAlpha : Tendsto (fun k => Q (φ k) * (Q (φ k))⁻¹ ^ j) atTop
        (𝓝 (S₀.scalar t x * (S₀.scalar t x)⁻¹ ^ j)) :=
      hQφ.mul ((hQφ.inv₀ W.scalar_pos.ne').pow j)
    have hBeta : Tendsto (fun k => C (φ k) * (C (φ k))⁻¹ ^ j) atTop (𝓝 (1 : ℝ)) := by
      simpa only [inv_one, one_pow, one_mul] using hCφ.mul ((hCφ.inv₀ one_ne_zero).pow j)
    have hh := DifferentialGeometry.Geometry.Metric.eventually_strict_weighted_error_norm_on_scaled_ball_of_uniform_perturbation
      (fun s => W.model.S.metric s) (A j) (B j) (fun k => A' (φ k) j)
      W.model.basepoint (modelRadius eps) hK
      (fun y hy => by
        obtain ⟨V₁, hV₁, hp₁, ht₁, hAc⟩ := hAreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₂, hV₂, hp₂, _ht₂, hBc⟩ := hBreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₃, hV₃, hp₃, _ht₃, hgc⟩ := solution_chartGram_contDiffOn_closed
          W.model.S W.model.isSolution (a := -2 * modelDepth eps - 2)
          (c := -2 * modelDepth eps - 1) (b := 0) (by linarith) (by linarith) hmodelSlab
          hmodelReg y
        refine ⟨V₁ ∩ (V₂ ∩ V₃), hV₁.inter (hV₂.inter hV₃), ⟨hp₁, hp₂, hp₃⟩,
          (fun z hz => ht₁ hz.1), ?_, ?_, ?_⟩
        · intro r s
          exact (hgc r s).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.2))
        · intro slots
          exact (hAc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.1))
        · intro slots
          exact (hBc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.1)))
      (fun y hy => uniform_pullback_time_tower_chart_jets_of_metric_convergence
        (fun k => S (φ k)) (fun k => hS (φ k)) S₀ hS₀ hac hcb hslab hreg W.embedding U hU
        A (fun k => A' (φ k)) (fun s y hy v => hA₀ s y hy v) (fun q s hs y _hy => hA q s hs y)
        (fun k s y hy v => hA'₀ (φ k) s y hy v) (fun k q s hs y _hy => hA' (φ k) q s hs y)
        R hconvφ y (hKU hy) j)
      (fun k => center (φ k)) (hcenterLim.comp hφtop) (fun _ => t) (fun k => Q (φ k))
      (fun k => C (φ k)) (fun k => Q (φ k) * (Q (φ k))⁻¹ ^ j)
      (fun k => C (φ k) * (C (φ k))⁻¹ ^ j)
      W.scalar_pos hc zero_lt_one tendsto_const_nhds hQφ hCφ hAlpha hBeta i hcmp
      (fun k s hs => hsrc k hs)
      (fun k s hs => by simpa only [parabolicTime, zero_add] using hmod k hs)
      (fun s hs => hsourceMap₀ hs)
      (fun s hs => by simpa only [div_one] using hmodelSub hs)
      (fun s hs y hy => by
        have hy' : y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
            (modelRadius eps) := by
          simpa only [hscaleOne] using hy
        simpa only [div_one, one_smul, hscaleOne] using hOld i j hij s hs y hy')
    simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, rescaledMetric, parabolicTime, zero_add] using hh
  have hfinite : {ij : ℕ × ℕ | ij.1 + 2 * ij.2 ≤ modelOrder eps}.Finite := by
    apply ((Finset.range (modelOrder eps + 1)).product
      (Finset.range (modelOrder eps + 1))).finite_toSet.subset
    intro ij hij
    change ij.1 + 2 * ij.2 ≤ modelOrder eps at hij
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  have hall := (Filter.eventually_all_finite hfinite).mpr (fun ij hij => hpair ij.1 ij.2 hij)
  obtain ⟨k, hk⟩ := hall.exists
  have hright : W.embedding (center (φ k)) = x' (φ k) := W.embedding.right_inv' (hxt k)
  have hnew := W.exists_recentered_strict_of_flow_time_towers (S (φ k)) (center (φ k)) t
    (hc k) (by rw [hright]; exact hQ k) W.time_mem
    (by rw [hright]; exact (hwin k).trans D.regular_subset)
    U hU (hbuff k) ((hcmp k).trans hKU) (A' (φ k)) B
    (fun s y hy v => hA'₀ (φ k) s y hy v) hB₀ (Icc c b) L
    (fun q s hs y => hA' (φ k) q s hs y) hB
    (by rw [hright]; exact hsrc k) (hmod k)
    (fun i j hij s hs y hy => by
      have hh := hk (i, j) hij s hs y hy
      simpa only [hright] using hh)
  apply (hbad k).1
  refine ⟨hwin k, ?_⟩
  rw [hright] at hnew
  exact hnew

theorem WindowedModelWitness.eventually_of_tendsto_flows
    {S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS₀ : IsSolutionOn S₀ D)
    {S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : ∀ n, IsSolutionOn (S n) D)
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S₀ D x t)
    (hwindow : Icc (t - (eps * S₀.scalar t x)⁻¹) t ⊆ D.regular)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < eps)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hconv : ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ D.carrier, ∀ i ≤ p, ∀ v : M,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i ((S n).metric τ) (S₀.metric τ) R v < e)
    {x' : ℕ → M} (hx' : Tendsto x' atTop (𝓝 x))
    (hscalar : Tendsto (fun n => (S n).scalar t (x' n)) atTop (𝓝 (S₀.scalar t x))) :
    ∀ᶠ n in atTop, Icc (t - (eps * (S n).scalar t (x' n))⁻¹) t ⊆ D.regular ∧
      Nonempty (WindowedModelWitness eps kappa (S n) D (x' n) t) := by
  have hconv' : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n).metric τ) (S₀.metric τ) R < e := by
    intro K _hK p e he
    filter_upwards [hconv p (e / 2) (half_pos he)] with n hn τ hτ
    exact (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall K p _ _ R (e / 2) (half_pos he).le
      fun i hi v _hv => (hn τ hτ i hi v).le).trans_lt (half_lt_self he)
  filter_upwards [W.eventually_strict_of_tendsto_flows hS₀ hS hwindow hstrict R hconv' hx'
    hscalar] with n hn
  obtain ⟨hwin, W', _, _⟩ := hn
  exact ⟨hwin, ⟨W'⟩⟩

theorem orientedWitness_eventually_of_tendsto_flows
    {S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS₀ : IsSolutionOn S₀ D)
    {S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : ∀ n, IsSolutionOn (S n) D)
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S₀ D x t)
    (o : TangentOrientationSection M) (oN : TangentOrientationSection W.model.M)
    (hO : ∀ y ∈ W.embedding.source, ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
      PreservesTangentOrientationAt oN o W.embedding y hf)
    (hwindow : Icc (t - (eps * S₀.scalar t x)⁻¹) t ⊆ D.regular)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < eps)
    (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n).metric τ) (S₀.metric τ) R < e)
    {x' : ℕ → M} (hx' : Tendsto x' atTop (𝓝 x))
    (hscalar : Tendsto (fun n => (S n).scalar t (x' n)) atTop (𝓝 (S₀.scalar t x))) :
    ∀ᶠ n in atTop, Icc (t - (eps * (S n).scalar t (x' n))⁻¹) t ⊆ D.regular ∧
      OrientedWitness (S n) D o eps kappa (x' n) t := by
  filter_upwards [W.eventually_strict_of_tendsto_flows hS₀ hS hwindow hstrict R hconv hx'
    hscalar] with n hn
  obtain ⟨hwin, W', horient, _⟩ := hn
  obtain ⟨oN', hO'⟩ := horient o oN hO
  exact ⟨hwin, W', oN', hO'⟩

end Perturbation

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
