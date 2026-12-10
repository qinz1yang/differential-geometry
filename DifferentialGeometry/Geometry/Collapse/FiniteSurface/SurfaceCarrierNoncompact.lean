module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrier
public import DifferentialGeometry.Geometry.Metric.Splitting.SurfaceFactor
public import DifferentialGeometry.Geometry.Metric.RiemannianManifoldTransport
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceOrientationNoncompact
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingOrientation
public import DifferentialGeometry.Geometry.Curvature.SplittingFactorCurvature
public import DifferentialGeometry.Topology.Manifold.AmbientSplitOrientation
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Topology.UniformSpace.Periodic

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Splitting DifferentialGeometry.Manifold
  DifferentialGeometry.Topology.Manifold

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

universe u v

theorem nonempty_orientation_of_splittingFactor_homeomorph {N W : Type u} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [MetricSpace W] {k : ℕ}
    {S : Type v} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∀ φ : S ≃ₜ {x : N // (e x).fst = 0},
      ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ →
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm →
      Nonempty (ManifoldOrientation (𝓡 2) S 2) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  intro φ hφ hφs
  have hr0 : ((k + 2 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  have h1k : (1 : ℕ∞ω) ≤ ((k + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hDφ : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x) := by
    intro x
    have hd := mfderiv_comp x (hφs.mdifferentiableAt hr0 (x := φ x))
      (hφ.mdifferentiableAt hr0 (x := x))
    have hid : (φ.symm : {x : N // (e x).fst = 0} → S) ∘ φ = id :=
      funext fun y => φ.symm_apply_apply y
    rw [hid, mfderiv_id] at hd
    intro a b hab
    exact (congrArg (fun L => L a) hd).trans
      ((congrArg (fun y => mfderiv 𝓘(ℝ, P) (𝓡 2) φ.symm (φ x) y) hab).trans
        (congrArg (fun L => L b) hd).symm)
  let oS := splittingCarrierOrientation G hk hnorm e (Module.Basis.singleton (Fin 1) ℝ)
    lineSurfaceIndex φ (hφ.of_le h1k) hDφ
    (smoothOrientationOfManifoldOrientation (𝓡 3) (DifferentialGeometry.ManifoldOrientation.cast (by simp) oN))
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 2) oS
  exact ⟨DifferentialGeometry.ManifoldOrientation.cast (by simp) O⟩

theorem surfaceFactor_smoothCarrier_noncompact {N W : Type u} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [SecondCountableTopology N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S),
      CompleteSpace S ∧ ConnectedSpace S ∧
      ∃ φ : S ≃ₜ {x : N // (e x).fst = 0},
        ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ ∧
        ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm ∧
        (∀ x y : S, dist (φ x) (φ y) = dist x y) ∧
        (∃ ψ : S ≃ᵢ W, ∀ x, ψ x = (e (φ x : N)).snd) ∧
        ∃ κ : ContMDiffRiemannianMetric (𝓡 2) ((k + 1 : ℕ) : ℕ∞ω) E2
            (TangentSpace (𝓡 2) : S → Type _),
          (∀ (x : S) (v w : TangentSpace (𝓡 2) x),
            κ.inner x v w = (inducedMetric G hk hnorm e).inner (φ x)
              (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x v) (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x w)) ∧
          (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
          (letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ.toRiemannianMetric⟩
           IsRiemannianManifold (𝓡 2) S ∧
           ∀ (x : S) (w : TangentSpace (𝓡 2) x),
             ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w))) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  let Z := {x : N // (e x).fst = 0}
  let _ : IsManifold 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) Z :=
    DifferentialGeometry.Analysis.withTop_natCast_add_two k ▸ splittingFactor_isManifold G hk hnorm e
  let L := splittingSurfaceModelEquiv
  let ZE := LinearModelChange Z L
  let _ : IsManifold (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) ZE := LinearModelChange.isManifold L
  let φ₀ : Diffeomorph (𝓡 2) 𝓘(ℝ, P) ZE Z ((k + 2 : ℕ) : ℕ∞ω) :=
    LinearModelChange.diffeomorph L
  let h' := inducedMetricNat G hk hnorm e
  obtain ⟨hE, -⟩ := exists_finite_order_pullback_metric_of_diffeomorph (k + 1) (k + 2)
    (k + 1) le_rfl le_rfl h' φ₀
  have hk2 : 2 ≤ k := by exact_mod_cast hk
  obtain ⟨s, A, hA⟩ : ∃ (s : Set ZE) (A : SmoothCompatibleAtlas E2 ZE s),
      A.IsCompatible (chartAt E2 : ZE → OpenPartialHomeomorph ZE E2) (k + 1 + 1) := by
    let _ : LocallyCompactSpace ZE := ChartedSpace.locallyCompactSpace E2 ZE
    let _ : TopologicalSpace.MetrizableSpace ZE :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable ZE
    let _ : MetricSpace ZE := TopologicalSpace.metrizableSpaceMetric ZE
    obtain ⟨s, A, -, hA, -⟩ :=
      Compactness.CheegerGromov.Limit.SmoothCarrier.exists_smoothCarrier_metric_with_derivative_orders (E := E2) (X := ZE) (K := k + 1)
        (by omega) hE
    exact ⟨s, A, hA⟩
  let _ : MetricSpace ZE := (inferInstance : MetricSpace Z)
  let S := Compactness.CheegerGromov.Limit.SmoothCarrier A
  have hCs : ContMDiff (𝓡 2) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) (Compactness.CheegerGromov.Limit.SmoothCarrier.toBase A) :=
    Compactness.CheegerGromov.Limit.SmoothCarrier.contMDiff_toBase_of_chartAt A (chartAt E2) (fun y => mem_range_self y) hA
  have hCs' : ContMDiff (𝓡 2) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) (Compactness.CheegerGromov.Limit.SmoothCarrier.ofBase A) :=
    Compactness.CheegerGromov.Limit.SmoothCarrier.contMDiff_ofBase_of_chartAt A (chartAt E2) (fun y => mem_range_self y) hA
  let f : Diffeomorph (𝓡 2) (𝓡 2) S ZE ((k + 2 : ℕ) : ℕ∞ω) :=
    ⟨Compactness.CheegerGromov.Limit.SmoothCarrier.equivBase A, hCs, hCs'⟩
  let Φ : Diffeomorph (𝓡 2) 𝓘(ℝ, P) S Z ((k + 2 : ℕ) : ℕ∞ω) := f.trans φ₀
  have hS : IsManifold (𝓡 2) ((k + 1 + 1 : ℕ) : ℕ∞ω) S :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨κ, hκ⟩ := exists_finite_order_pullback_metric_of_diffeomorph (k + 1) (k + 2) (k + 1)
    le_rfl le_rfl h' Φ
  have h3Z : IsManifold 𝓘(ℝ, P) 3 Z := IsManifold.of_le (n := ((k + 2 : ℕ) : ℕ∞ω))
    (by exact_mod_cast (show 3 ≤ k + 2 by omega))
  have hn2 : (2 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
  have hsecS : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w := by
    intro x v w
    rw [Curvature.sectionalCurvature_eq_of_partialDiffeomorph_pullback_cross κ h' hn2 hn2
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE Φ.toPartialDiffeomorph
        (by exact_mod_cast (show 3 ≤ k + 2 by omega)))
      (fun q _ v' w' => hκ q v' w') (mem_univ x) v w]
    exact Curvature.inducedMetric_sectionalCurvature_nonneg G hk hnorm e hsec _ _ _
  have hinner : ∀ (x : S) (v w : TangentSpace (𝓡 2) x),
      κ.inner x v w = (inducedMetric G hk hnorm e).inner (Φ.toHomeomorph x)
        (mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x v)
        (mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x w) :=
    fun x v w => hκ x v w
  have hcZ : CompleteSpace ZE := completeSpace_splittingFactor e
  have hconnZ : ConnectedSpace Z := connectedSpace_splittingFactor e
  have hconnS : ConnectedSpace S :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have hdist : ∀ x y : S, dist (Φ.toHomeomorph x) (Φ.toHomeomorph y) = dist x y :=
    fun _ _ => rfl
  let Φi : S ≃ᵢ Z := ⟨Φ.toHomeomorph.toEquiv, Isometry.of_dist_eq hdist⟩
  let ψ : S ≃ᵢ W := Φi.trans (splittingFactorEquiv e).symm
  have hψ : ∀ x, ψ x = (e (Φ.toHomeomorph x : N)).snd := fun _ => rfl
  let bZ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ, P) z) :=
    ⟨(inducedMetric G hk hnorm e).toRiemannianMetric⟩
  have hRZ : IsRiemannianManifold 𝓘(ℝ, P) Z :=
    (surfaceFactor_of_exactSplitting_noncompact G hk hnorm hsec e).2.2.2.2.1
  let bS : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ.toRiemannianMetric⟩
  have h1S : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hnormS : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)) :=
    fun x w => Compactness.CheegerGromov.Limit.enorm_tangent_eq_sqrt_inner κ x w
  have hiso : ∀ (x : S) (v : TangentSpace (𝓡 2) x),
      ‖mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x v‖ₑ = ‖v‖ₑ := by
    intro x v
    calc
      ‖mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x v‖ₑ =
          ENNReal.ofReal (Real.sqrt ((inducedMetric G hk hnorm e).inner
            (Φ.toHomeomorph x) (mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x v)
            (mfderiv (𝓡 2) 𝓘(ℝ, P) Φ.toHomeomorph x v))) :=
        Compactness.CheegerGromov.Limit.enorm_tangent_eq_sqrt_inner (inducedMetric G hk hnorm e) _ _
      _ = ENNReal.ofReal (Real.sqrt (κ.inner x v v)) :=
        congrArg (fun a : ℝ => ENNReal.ofReal (Real.sqrt a)) (hinner x v v).symm
      _ = ‖v‖ₑ := (hnormS x v).symm
  have h1 : (1 : ℕ∞ω) ≤ ((k + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hRS : IsRiemannianManifold (𝓡 2) S :=
    DifferentialGeometry.Geometry.Metric.isRiemannianManifold_of_enorm_mfderiv_eq_cross Φ.toHomeomorph Φ.toHomeomorph.symm
      (Φ.contMDiff.of_le h1) (Φ.symm.contMDiff.of_le h1) Φ.toHomeomorph.apply_symm_apply
      Φ.toHomeomorph.symm_apply_apply hiso hdist
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, hconnS,
    Φ.toHomeomorph, Φ.contMDiff, Φ.symm.contMDiff, hdist, ⟨ψ, hψ⟩, κ, hinner, hsecS,
    hRS, hnormS⟩

theorem surfaceFactor_smoothCarrier_oriented_noncompact {N W : Type u} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [SecondCountableTopology N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S),
      CompleteSpace S ∧ ConnectedSpace S ∧ Nonempty (ManifoldOrientation (𝓡 2) S 2) ∧
      ∃ φ : S ≃ₜ {x : N // (e x).fst = 0},
        ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ ∧
        ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm ∧
        (∀ x y : S, dist (φ x) (φ y) = dist x y) ∧
        (∃ ψ : S ≃ᵢ W, ∀ x, ψ x = (e (φ x : N)).snd) ∧
        ∃ κ : ContMDiffRiemannianMetric (𝓡 2) ((k + 1 : ℕ) : ℕ∞ω) E2
            (TangentSpace (𝓡 2) : S → Type _),
          (∀ (x : S) (v w : TangentSpace (𝓡 2) x),
            κ.inner x v w = (inducedMetric G hk hnorm e).inner (φ x)
              (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x v) (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x w)) ∧
          (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
          (letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ.toRiemannianMetric⟩
           IsRiemannianManifold (𝓡 2) S ∧
           ∀ (x : S) (w : TangentSpace (𝓡 2) x),
             ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w))) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  obtain ⟨S, mS, cS, iS, hc, hconn, φ, hφ, hφs, hdist, hψ, κ, hκ, hsecS, hR⟩ :=
    surfaceFactor_smoothCarrier_noncompact G hk hnorm hsec e
  exact ⟨S, mS, cS, iS, hc, hconn,
    nonempty_orientation_of_splittingFactor_homeomorph G hk hnorm oN e φ hφ hφs,
    φ, hφ, hφs, hdist, hψ, κ, hκ, hsecS, hR⟩

theorem surfaceFactor_smoothCarrier_of_finite_limit_noncompact {N W : Type u} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [ProperSpace N] [ConnectedSpace N]
    [MetricSpace W] (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E3) N)
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S),
      CompleteSpace S ∧ ConnectedSpace S ∧ Nonempty (S ≃ᵢ W) ∧
      ∃ κ : ContMDiffRiemannianMetric (𝓡 2) ((K - 2 + 1 : ℕ) : ℕ∞ω) E2
          (TangentSpace (𝓡 2) : S → Type _),
        (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
        (letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ.toRiemannianMetric⟩
         IsRiemannianManifold (𝓡 2) S) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) N := hRiem
  have hsec' : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x),
      0 ≤ (finiteMetricReindex K hK G).sectionalCurvature x v w := fun x v w => hsec x v w
  obtain ⟨S, mS, cS, iS, hc, hconn, φ, -, -, -, ⟨ψ, -⟩, κ, -, hsecS, hR, -⟩ :=
    surfaceFactor_smoothCarrier_noncompact (finiteMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
      (finiteMetricReindex_enorm K hK G) hsec' e
  exact ⟨S, mS, cS, iS, hc, hconn, ⟨ψ⟩, κ, hsecS, hR⟩

end DifferentialGeometry.Geometry.Collapse
