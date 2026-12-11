module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.LatticeQuotient
public import DifferentialGeometry.Geometry.Metric.FlatTorus.BallVolume
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularChartFamily
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
open Set Function _root_.Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Filter Set
open scoped Topology
open Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped ContDiff Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods)

def e3Orientation : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
  (Module.finBasis ℝ E3).orientation

def torPiDeriv (z : E3) : E3 ≃L[ℝ] E3 :=
  (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv (by simp) z

theorem torPiDeriv_coe (z : E3) :
    (torPiDeriv Λ z : E3 →L[ℝ] E3) = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) z :=
  (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv_coe (by simp) z

theorem torPiDeriv_add (z : E3) (n : DifferentialGeometry.FlatTorus.TorusGroup Λ) :
    torPiDeriv Λ (z + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = torPiDeriv Λ z := by
  apply ContinuousLinearEquiv.coe_inj.mp
  rw [torPiDeriv_coe, torPiDeriv_coe]
  have hcomp : DifferentialGeometry.FlatTorus.torPi Λ ∘ (fun w : E3 => w + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = DifferentialGeometry.FlatTorus.torPi Λ := by
    funext w
    exact (DifferentialGeometry.FlatTorus.torPi_eq_iff.mpr ⟨n, rfl⟩).symm
  have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) (z + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) :=
    ((DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).contMDiff.mdifferentiable (by simp)) _
  have ht : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun w : E3 => w + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) z :=
    (differentiableAt_id.add_const _).mdifferentiableAt
  have h := mfderiv_comp z hd ht
  rw [hcomp] at h
  have hτ : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun w : E3 => w + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) z =
      ContinuousLinearMap.id ℝ E3 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).add_const _).fderiv
  rw [h, hτ]
  rfl

open scoped Classical in
def torChartDeriv (p : DifferentialGeometry.FlatTorus.Tor Λ) (z : E3) : E3 ≃L[ℝ] E3 :=
  if hz : DifferentialGeometry.FlatTorus.torPi Λ z ∈ (chartAt E3 p).source then
    (torPiDeriv Λ z).trans (preferredChartTangentEquiv 𝓘(ℝ, E3) p (DifferentialGeometry.FlatTorus.torPi Λ z) hz)
  else ContinuousLinearEquiv.refl ℝ E3

theorem torChartDeriv_eq (p : DifferentialGeometry.FlatTorus.Tor Λ) {z : E3}
    (hz : DifferentialGeometry.FlatTorus.torPi Λ z ∈ (chartAt E3 p).source) :
    (torChartDeriv Λ p z : E3 →L[ℝ] E3) =
      fderiv ℝ (extChartAt 𝓘(ℝ, E3) p ∘ DifferentialGeometry.FlatTorus.torPi Λ) z := by
  have hc : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (extChartAt 𝓘(ℝ, E3) p) (DifferentialGeometry.FlatTorus.torPi Λ z) :=
    mdifferentiableAt_extChartAt hz
  have hpi : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) z :=
    ((DifferentialGeometry.FlatTorus.contMDiff_torPi Λ) z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hc hpi
  ext v
  have h1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (extChartAt 𝓘(ℝ, E3) p ∘ DifferentialGeometry.FlatTorus.torPi Λ) z v =
      fderiv ℝ (extChartAt 𝓘(ℝ, E3) p ∘ DifferentialGeometry.FlatTorus.torPi Λ) z v := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← h1, h]
  simp only [torChartDeriv, hz, ↓reduceDIte]
  rfl

theorem continuousOn_torChartDeriv (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    ContinuousOn (fun z => (torChartDeriv Λ p z : E3 →L[ℝ] E3))
      (DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source) := by
  have hφ : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (extChartAt 𝓘(ℝ, E3) p ∘ DifferentialGeometry.FlatTorus.torPi Λ)
      (DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source) :=
    (contMDiffOn_extChartAt).comp (DifferentialGeometry.FlatTorus.contMDiff_torPi Λ).contMDiffOn (fun _ hz => hz)
  have hd := (contMDiffOn_iff_contDiffOn.mp hφ).continuousOn_fderiv_of_isOpen
    (DifferentialGeometry.FlatTorus.isOpen_torChartPre Λ p) (by simp)
  exact hd.congr fun z hz => torChartDeriv_eq Λ p hz

def torOrientationVal (y : DifferentialGeometry.FlatTorus.Tor Λ) : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
  Orientation.map _ (torPiDeriv Λ (torLift Λ y)).toLinearEquiv e3Orientation

theorem torOrientationVal_chart (p : DifferentialGeometry.FlatTorus.Tor Λ) (z : E3)
    (hz : DifferentialGeometry.FlatTorus.torPi Λ z ∈ (chartAt E3 p).source) :
    Orientation.map (Fin (Module.finrank ℝ E3))
        (preferredChartTangentEquiv 𝓘(ℝ, E3) p (DifferentialGeometry.FlatTorus.torPi Λ z) hz).toLinearEquiv
        (torOrientationVal Λ (DifferentialGeometry.FlatTorus.torPi Λ z)) =
      Orientation.map (Fin (Module.finrank ℝ E3)) (torChartDeriv Λ p z).toLinearEquiv
        e3Orientation := by
  obtain ⟨m, hm⟩ := DifferentialGeometry.FlatTorus.torPi_eq_iff.mp (torPi_torLift Λ (DifferentialGeometry.FlatTorus.torPi Λ z)).symm
  have hderiv : torPiDeriv Λ (torLift Λ (DifferentialGeometry.FlatTorus.torPi Λ z)) =
      torPiDeriv Λ z :=
    (congrArg (torPiDeriv Λ) hm).trans (torPiDeriv_add Λ z m)
  rw [torOrientationVal, hderiv,
    DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans]
  simp only [torChartDeriv, hz, ↓reduceDIte]
  rfl

attribute [local instance] DifferentialGeometry.Topology.Orientation.VectorBundle.orientationTopology

local instance instDiscreteOrientation :
    DiscreteTopology (Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) := ⟨rfl⟩

def torSmoothOrientation : SmoothOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
  ⟨torOrientationVal Λ, fun p => by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨x, hx⟩ := x
    have hxtπ : DifferentialGeometry.FlatTorus.torPi Λ (torLift Λ x) = x := torPi_torLift Λ x
    have hxO : torLift Λ x ∈ DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source := by
      rw [Set.mem_preimage, hxtπ]
      exact hx
    let o₁ := Orientation.map (Fin (Module.finrank ℝ E3))
      (torChartDeriv Λ p (torLift Λ x)).toLinearEquiv e3Orientation
    have hG := (DifferentialGeometry.Topology.Orientation.VectorBundle.continuousOn_orientation_transport
      (n := Module.finrank ℝ E3) rfl (torChartDeriv Λ p)
      (continuousOn_torChartDeriv Λ p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ e3Orientation⟩)
    have hGx := (hG.continuousAt ((DifferentialGeometry.FlatTorus.isOpen_torChartPre Λ p).mem_nhds hxO))
      ((isOpen_discrete {o₁}).mem_nhds rfl)
    have hW : {z | Orientation.map (Fin (Module.finrank ℝ E3))
        (torChartDeriv Λ p z).toLinearEquiv e3Orientation = o₁} ∩
        DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source ∈ 𝓝 (torLift Λ x) :=
      Filter.inter_mem hGx ((DifferentialGeometry.FlatTorus.isOpen_torChartPre Λ p).mem_nhds hxO)
    have himg := (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).isOpenMap.image_mem_nhds hW
    rw [hxtπ] at himg
    filter_upwards [(continuous_subtype_val.tendsto ⟨x, hx⟩) himg] with y hy
    obtain ⟨z, ⟨hzG, hzO⟩, hzy⟩ := hy
    have h1 := torOrientationVal_chart Λ p z hzO
    have h2 := torOrientationVal_chart Λ p (torLift Λ x) hxO
    simp only [hzy, hxtπ] at h1 h2
    rw [h1, h2]
    exact hzG⟩

def torOrientation : ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) 3 :=
  cast (congrArg (fun n : ℕ => ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) n)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))
    (exists_manifoldOrientation_eq_of_smoothOrientation 𝓘(ℝ, E3)
      (torSmoothOrientation Λ)).choose


end

section

abbrev torManifold (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : ConnectedClosedOrientedManifold.{0} 3 where
  Carrier := DifferentialGeometry.FlatTorus.Tor Λ
  orientation := torOrientation Λ
  connected := inferInstance

abbrev torCarrier (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : CompactCarrier.{0} :=
  Geometrization.carrier (torManifold Λ)

def torClosedModel (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    Boundary.ClosedModel (torCarrier Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) where
  X := DifferentialGeometry.FlatTorus.Tor Λ
  mX := DifferentialGeometry.FlatTorus.torusMetricSpace Λ
  ψ := Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞
  gX := DifferentialGeometry.FlatTorus.torMetric Λ
  metric_eq := (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl _).symm
  hmetric := DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ

theorem torCarrier_facts (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : Boundary.ClosedMemberFacts (torCarrier Λ) :=
  ⟨closedCarrier_boundary_eq_empty (torManifold Λ), inferInstance⟩

theorem torClosedModel_X (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).X = DifferentialGeometry.FlatTorus.Tor Λ :=
  rfl

theorem torClosedModel_gX (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).gX = DifferentialGeometry.FlatTorus.torMetric Λ :=
  rfl

theorem torClosedModel_psi (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x : DifferentialGeometry.FlatTorus.Tor Λ) :
    (torClosedModel Λ).ψ x = x :=
  rfl

theorem torClosedModel_orientation (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).orientation = torOrientation Λ := by
  refine ManifoldOrientation.ext fun (x : DifferentialGeometry.FlatTorus.Tor Λ) => ?_
  have h := (torClosedModel Λ).orientation_map_eq x
  have hrefl : (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡 3)
      (𝓡 3) (Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞)
      (fun x => ((Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞).mfderivToContinuousLinearEquiv
        (by simp) x).bijective)
      x).toLinearEquiv = LinearEquiv.refl ℝ E3 := by
    refine LinearEquiv.ext fun v => ?_
    change mfderiv (𝓡 3) (𝓡 3) (id : DifferentialGeometry.FlatTorus.Tor Λ → DifferentialGeometry.FlatTorus.Tor Λ) x v = v
    rw [mfderiv_id]
    rfl
  erw [hrefl, Orientation.map_refl] at h
  exact h

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegModel : Boundary.ClosedModel
    (torCarrier (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
    (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)) :=
  torClosedModel (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)

def torRegClosedFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroSublevelTypes (torRegModel R).X (torRegModel R).gX
      (torRegModel R).hmetric (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β
      R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
      (torRegModel R).orientation :=
  torusRegularChartFamilyWithZeroSublevelTypes R hT hlc Kf δ εr Λz (torRegModel R).orientation

theorem torRegClosedFamily_selected (Kf : ℕ) (δ εr Λz : ℝ) :
    ∀ c (hc : c ∈ (torRegClosedFamily R hT hlc Kf δ εr Λz).zero.centres),
      ∃ s ∈ Icc R.later.split.T₀ R.later.split.V, ∃ hs : 0 < s,
        ((torRegClosedFamily R hT hlc Kf δ εr Λz).zero.zero c hc).radius = s * (1 : ℝ) ∧
          radialConeWitnessAt (torRegModel R).gX Kf εr R.later.err.co.e₀ δ c (1 : ℝ) s one_pos
            hs :=
  fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyInstance (Kf : ℕ) (δ εr Λz : ℝ)
    (hwin : ∀ p : (torRegModel R).X,
      Comparison.Volume.firstVolumeScale (torRegModel R).gX p R.later.scale.w / 2 < (1 : ℝ) ∧
        (1 : ℝ) < 2 * Comparison.Volume.firstVolumeScale (torRegModel R).gX p (closedWPrime R.later.scale))
    (hwit : radialConeWitness (torRegModel R).gX Kf R.later.scale.Λ R.later.scale.w εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V δ) :
    ClosedFamilyInstanceOriented Kf R (torRegModel R) δ εr Λz :=
  ⟨fun _ => 1, fun _ => one_pos, hwin, torRegClosedFamily R hT hlc Kf δ εr Λz, hwit,
    torRegClosedFamily_selected R hT hlc Kf δ εr Λz⟩

end Register


end

section

theorem exists_closedLater_smallW (D : ClosedEarlyData) (T : ClosedStaticThresholds D)
    (st : ClosedStage D) :
    ∃ la : ClosedStaticChoices D T st, la.scale.w ≤ 3 / 10 * la.excl.β₂ := by
  have hC := D.C_pos
  have he := st.e_pos
  obtain ⟨β₃, hβ₃, hβ₃l⟩ := exists_between T.threeSplittingExclusionBound_pos
  obtain ⟨θs, hθs, hθsl⟩ := exists_between (show 0 < st.e 2 / (10 * D.C 2) by
    have := hC 2; have := he 2; positivity)
  obtain ⟨θe, hθe, hθel⟩ := exists_between
    (show 0 < min (st.e 1 / (10 * D.C 1)) (1 / 100) by
      have := hC 1; have := he 1; exact lt_min (by positivity) (by norm_num))
  obtain ⟨θ₂, hθ₂, hθ₂l⟩ := exists_between (show 0 < st.e 0 / (100 * D.C 0 ^ 2) by
    have := hC 0; have := he 0; positivity)
  have hcu := T.circleUp_pos st β₃ θs θe θ₂
  obtain ⟨γ, hγ, hγl⟩ := exists_between
    (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 12 by positivity) hcu)
  obtain ⟨E, hE, hEl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  obtain ⟨δ, hδ, hδl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  obtain ⟨γc, hγc, hγcl⟩ := exists_between hcu
  let cp : ClosedCirclePrefix := ⟨θs, θe, θ₂, γ, E, δ, γc⟩
  obtain ⟨β₂, hβ₂, hβ₂l⟩ := exists_between
    (lt_min (T.β₂Up_pos st cp β₃) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨βc, hβc, hβcl⟩ := exists_between
    (lt_min (lt_min (show 0 < γc / 1000 by positivity) hcu) (show 0 < β₂ / 3 by positivity))
  let ci : ClosedCircleParameters := ⟨θs, θe, θ₂, γ, E, δ, γc, βc⟩
  obtain ⟨Δ, hΔ⟩ : ∃ x, max (10 ^ 6) (max (100 / β₂) (T.ΔLow st ci β₃ β₂)) < x :=
    ⟨_, lt_add_one _⟩
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hΔ.le)
  let ex : ClosedExclusions := ⟨β₃, β₂, Δ⟩
  have heu := T.errorsUp_pos st ci ex
  have hLpos : 0 < closedLongLength ex := by unfold closedLongLength; positivity
  have hqb : 0 < min (min (θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength ex)))
      (T.errorsUp st ci ex) :=
    lt_min (lt_min (by positivity) (by positivity)) heu
  obtain ⟨qe, hqe, hqel⟩ := exists_between hqb
  obtain ⟨qs, hqs, hqsl⟩ := exists_between hqb
  obtain ⟨ve, hve, hvel⟩ := exists_between (lt_min (show 0 < θe / 100 by positivity) heu)
  obtain ⟨ε, hε, hεl⟩ := exists_between heu
  obtain ⟨ζ, hζ, hζl⟩ := exists_between heu
  obtain ⟨e₀, he₀, he₀l⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 1000 by norm_num) heu)
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 100 by norm_num) heu)
  let co : ClosedCoordErrors := ⟨qe, qs, ve, ε, ζ, e₀, ε₀⟩
  have hsu := T.sectionUp_pos st ci ex co
  obtain ⟨τ, hτ, hτl⟩ := exists_between
    (lt_min (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
      (show 0 < β₂ / (4 * Δ) by positivity))
  obtain ⟨μ, hμ, hμl⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
  let bd : ClosedBorder := ⟨τ, μ⟩
  have hW := T.coarseBorderBound_pos st ci ex co bd
  obtain ⟨b', hb', hb'l⟩ := exists_between
    (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  obtain ⟨s', hs', hs'l⟩ := exists_between
    (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  let wk : ClosedWeak := ⟨b', s'⟩
  obtain ⟨s, hs, hsl⟩ := exists_between
    (lt_min (show 0 < 1 / 10 ^ 5 * min b' s' by have := lt_min hb' hs'; positivity)
      (T.endpointUp_pos st ci ex co bd wk))
  obtain ⟨σ, hσ, hσl⟩ := exists_between
    (lt_min (T.σcolUp_pos st ci ex co bd wk s) one_pos)
  let er : ClosedErrorParameters := ⟨co, bd, wk, s, σ⟩
  set Cρ := closedStaticScaleConstant D T st with hCρ
  have hCρpos : 0 < Cρ := by
    have := D.bcut_pos
    have := D.one_le_L₀
    have := T.Nb_nonneg st
    have := T.cw_nonneg st
    have := st.Sig_pos 0
    rw [hCρ]
    unfold closedStaticScaleConstant
    positivity
  obtain ⟨Λ, hΛ, hΛl⟩ := exists_between (show 0 < min (T.scaleUp st ci ex er)
      (min (1 / 10 ^ 5 / closedLongLength ex) (min (1 / 10 ^ 8 / (100 * Δ))
        (min (1 / 10 ^ 6 / (Cρ * Δ)) (min (st.e 0 / (1000 * D.C 0) / Δ)
          (min (1 / (100 * (2 * 10 ^ 6) * Δ)) (s' / (10 ^ 8 * Δ ^ 2))))))) by
    have := hC 0; have := he 0
    exact lt_min (T.scaleUp_pos st ci ex er) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  simp only [lt_min_iff] at hΛl
  obtain ⟨hΛ1, hΛ2, hΛ3, hΛ4, hΛ5, hΛ6, hΛ7⟩ := hΛl
  obtain ⟨w, hw, hwl'⟩ := exists_between (lt_min (lt_min (T.wUp_pos st ci ex er Λ)
    (show 0 < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume by unfold Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume; positivity))
    (show 0 < 3 / 10 * β₂ by positivity))
  have hwl : w < min (T.wUp st ci ex er Λ) Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume :=
    lt_of_lt_of_le hwl' (min_le_left _ _)
  have hwβ : w ≤ 3 / 10 * β₂ := (lt_of_lt_of_le hwl' (min_le_right _ _)).le
  let sc : ClosedScales := ⟨Λ, w⟩
  obtain ⟨b, hb, hbl⟩ := exists_between
    (lt_min (T.splitUp_pos st ci ex er sc) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨β₁, hβ₁, hβ₁l⟩ := exists_between
    (lt_min (T.β₁Up_pos st ci ex er sc b) (lt_min hβ₂ hζ))
  let T₀ := max (1600 * closedLongLength ex) (T.T₀Low st ci ex er sc b β₁)
  let sp : ClosedSplittings := ⟨b, β₁, T₀, T.volumeScale st ci ex er sc b β₁ T₀⟩
  let Lm := max (400 * sp.V) (T.LmaxLow st ci ex er sc sp) + 1
  obtain ⟨α₀, hα₀⟩ := (tendsto_atTop.mp T.H_tendsto (400 * sp.V + 1)).exists_forall_of_atTop
  refine ⟨{
    circle := ci, excl := ex, err := er, scale := sc, split := sp, Lmax := Lm
    tail := max (T.tailLow st ci ex er sc sp Lm) α₀
    edpβ := 1 / 2000, edpH := 1 / 2000
    β₃_pos := hβ₃, β₃_lt := hβ₃l
    θs_pos := hθs, θs_lt := hθsl, θe_pos := hθe, θe_lt := hθel, θ₂_pos := hθ₂, θ₂_lt := hθ₂l
    γ_pos := hγ, γ_lt := hγl, E_pos := hE, E_lt := hEl, δ_pos := hδ, δ_lt := hδl
    γc_pos := hγc, γc_lt := hγcl
    β₂_pos := hβ₂, β₂_lt := hβ₂l, βc_pos := hβc, βc_lt := hβcl, Δ_gt := hΔ
    qe_pos := hqe, qe_lt := hqel, qs_pos := hqs, qs_lt := hqsl, ve_pos := hve, ve_lt := hvel
    ε_pos := hε, ε_lt := hεl, ζ_pos := hζ, ζ_lt := hζl
    e₀_pos := he₀, e₀_lt := he₀l, ε₀_pos := hε₀, ε₀_lt := hε₀l
    τ_pos := hτ, τ_lt := (lt_min_iff.mp hτl).1
    τ_Δ := ?_, μ_pos := hμ, μ_lt := hμl, b'_pos := hb', b'_lt := hb'l
    s'_pos := hs', s'_lt := hs'l, s_pos := hs, s_lt := hsl, σcol_pos := hσ, σcol_lt := hσl
    Λ_pos := hΛ, Λ_lt := hΛ1, regScale_L := ?_, hundred_mul_Δ_mul_scale_lt := ?_, regScale_Cρ := ?_
    regScale_e := ?_, regScale_two := ?_, scale_lt_s' := hΛ7
    w_pos := hw, w_lt := hwl, b_pos := hb, b_lt := hbl, β₁_pos := hβ₁, β₁_lt := hβ₁l
    T₀_ge := le_rfl, V_eq := rfl, Lmax_gt := lt_add_one _, tail_ge := le_max_left _ _
    H_gt := ?_
    edpβ_pos := by norm_num, edpβ_lt := by norm_num
    edpH_pos := by norm_num, edpH_lt := by norm_num }, hwβ⟩
  · have h := (lt_div_iff₀ (show 0 < 4 * Δ by positivity)).mp (lt_min_iff.mp hτl).2
    change 4 * τ * Δ < β₂
    calc 4 * τ * Δ = τ * (4 * Δ) := by ring
      _ < β₂ := h
  · have h := (lt_div_iff₀ hLpos).mp hΛ2
    change closedLongLength ex * Λ < 1 / 10 ^ 5
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < 100 * Δ by positivity)).mp hΛ3
    change 100 * Δ * Λ < 1 / 10 ^ 8
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < Cρ * Δ by positivity)).mp hΛ4
    change Cρ * Δ * Λ < 1 / 10 ^ 6
    rwa [mul_comm]
  · have h := (lt_div_iff₀ hΔpos).mp hΛ5
    change Δ * Λ < st.e 0 / (1000 * D.C 0)
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < 100 * (2 * 10 ^ 6) * Δ by positivity)).mp hΛ6
    change 100 * (2 * 10 ^ 6) * Δ * Λ < 1
    rwa [mul_comm]
  · intro α hα
    have := hα₀ α ((le_max_right _ _).trans hα)
    linarith


end

section

section Register

theorem closedWPrime_lt_cube (sc : ClosedScales) (hΛ : 0 < sc.Λ) (hw : 0 < sc.w) :
    closedWPrime sc < sc.w * sc.Λ ^ 3 / 16 := by
  unfold closedWPrime
  have h1 : 2 * sc.Λ⁻¹ < 1 + 2 * sc.Λ⁻¹ := by linarith
  have h2 : 0 < 2 * sc.Λ⁻¹ := by positivity
  have h3 : (2 * sc.Λ⁻¹) ^ 3 < (1 + 2 * sc.Λ⁻¹) ^ 3 := pow_lt_pow_left₀ h1 h2.le (by norm_num)
  have h4 : (2 * sc.Λ⁻¹) ^ 3 = 8 / sc.Λ ^ 3 := by
    rw [mul_pow, inv_pow]; ring
  have hpos : 0 < 2 * (1 + 2 * sc.Λ⁻¹) ^ 3 := by positivity
  rw [div_lt_iff₀ hpos]
  have h5 : sc.w * sc.Λ ^ 3 / 16 * (2 * (1 + 2 * sc.Λ⁻¹) ^ 3) >
      sc.w * sc.Λ ^ 3 / 16 * (2 * (8 / sc.Λ ^ 3)) := by
    have : 0 < sc.w * sc.Λ ^ 3 / 16 := by positivity
    have : 2 * (8 / sc.Λ ^ 3) < 2 * (1 + 2 * sc.Λ⁻¹) ^ 3 := by rw [← h4]; linarith
    exact mul_lt_mul_of_pos_left this ‹0 < sc.w * sc.Λ ^ 3 / 16›
  have h6 : sc.w * sc.Λ ^ 3 / 16 * (2 * (8 / sc.Λ ^ 3)) = sc.w := by
    field_simp
    norm_num
  linarith

theorem closedWPrime_pos (sc : ClosedScales) (hΛ : 0 < sc.Λ) (hw : 0 < sc.w) :
    0 < closedWPrime sc := by
  unfold closedWPrime
  positivity

theorem closedWPrime_lt_half (sc : ClosedScales) (hΛ : 0 < sc.Λ) (hw : 0 < sc.w) :
    closedWPrime sc < sc.w / 2 := by
  unfold closedWPrime
  have h1 : 1 < (1 + 2 * sc.Λ⁻¹) ^ 3 := by
    have : 1 < 1 + 2 * sc.Λ⁻¹ := by have : 0 < sc.Λ⁻¹ := inv_pos.mpr hΛ; linarith
    exact one_lt_pow₀ this (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} {st : ClosedStage D}
  (L : ClosedStaticChoices D T st)

theorem ClosedStaticChoices.lambda_lt_beta2 : L.scale.Λ < L.excl.β₂ / 10 ^ 12 := by
  have hβ := L.β₂_pos
  have hΛ := L.Λ_pos
  have hΔ : 100 / L.excl.β₂ < L.excl.Δ := by
    have h1 : max (100 / L.excl.β₂) (T.ΔLow st L.circle L.excl.β₃ L.excl.β₂) < L.excl.Δ :=
      lt_of_le_of_lt (le_max_right _ _) L.Δ_gt
    exact lt_of_le_of_lt (le_max_left _ _) h1
  have hΔ' : 100 < L.excl.Δ * L.excl.β₂ := by
    rwa [div_lt_iff₀ hβ] at hΔ
  have hΔpos : 0 < L.excl.Δ := (div_pos (by norm_num) hβ).trans hΔ
  have h100 := L.hundred_mul_Δ_mul_scale_lt
  rw [lt_div_iff₀ (by positivity)]
  have key : L.scale.Λ * 10 ^ 12 * L.excl.Δ < L.excl.β₂ * L.excl.Δ := by
    nlinarith
  exact lt_of_mul_lt_mul_right key hΔpos.le

theorem ClosedStaticChoices.w_lt_unitBall : L.scale.w < 4 * Real.pi / 3 :=
  (L.w_lt.trans_le (min_le_right _ _)).trans_eq rfl

theorem ClosedStaticChoices.wPrime_lt_beta2_cube :
    closedWPrime L.scale < L.excl.β₂ ^ 3 / 10 ^ 36 := by
  have hβ := L.β₂_pos
  have hΛ := L.Λ_pos
  have hw := L.w_pos
  have hwc := L.w_lt_unitBall
  have h1 := closedWPrime_lt_cube L.scale hΛ hw
  have h2 := L.lambda_lt_beta2
  have h3 : L.scale.Λ ^ 3 < (L.excl.β₂ / 10 ^ 12) ^ 3 := pow_lt_pow_left₀ h2 hΛ.le (by norm_num)
  have h4 : (L.excl.β₂ / 10 ^ 12) ^ 3 = L.excl.β₂ ^ 3 / 10 ^ 36 := by
    rw [div_pow]; norm_num
  have hpi := Real.pi_lt_d2
  have h5 : L.scale.w * L.scale.Λ ^ 3 / 16 ≤ 4 * Real.pi / 3 * L.scale.Λ ^ 3 / 16 := by
    have : 0 < L.scale.Λ ^ 3 := by positivity
    gcongr
  have h6 : 4 * Real.pi / 3 * L.scale.Λ ^ 3 / 16 ≤ L.scale.Λ ^ 3 := by
    have : 0 < L.scale.Λ ^ 3 := by positivity
    nlinarith
  linarith

theorem ClosedStaticChoices.wPrime_lt_w_beta2_cube :
    closedWPrime L.scale < L.scale.w * L.excl.β₂ ^ 3 / 10 ^ 36 := by
  have hβ := L.β₂_pos
  have hΛ := L.Λ_pos
  have hw := L.w_pos
  have h1 := closedWPrime_lt_cube L.scale hΛ hw
  have h3 : L.scale.Λ ^ 3 < (L.excl.β₂ / 10 ^ 12) ^ 3 :=
    pow_lt_pow_left₀ L.lambda_lt_beta2 hΛ.le (by norm_num)
  have h4 : (L.excl.β₂ / 10 ^ 12) ^ 3 = L.excl.β₂ ^ 3 / 10 ^ 36 := by
    rw [div_pow]; norm_num
  have h5 : 0 < L.excl.β₂ ^ 3 / 10 ^ 36 := by positivity
  have h6 : L.scale.w * L.scale.Λ ^ 3 / 16 ≤ L.scale.w * L.scale.Λ ^ 3 := by
    have : 0 < L.scale.w * L.scale.Λ ^ 3 := by positivity
    linarith
  have h7 : L.scale.w * L.scale.Λ ^ 3 ≤ L.scale.w * (L.excl.β₂ ^ 3 / 10 ^ 36) :=
    mul_le_mul_of_nonneg_left (by linarith) hw.le
  calc closedWPrime L.scale < L.scale.w * L.scale.Λ ^ 3 / 16 := h1
    _ ≤ L.scale.w * (L.excl.β₂ ^ 3 / 10 ^ 36) := h6.trans h7
    _ = L.scale.w * L.excl.β₂ ^ 3 / 10 ^ 36 := by ring

end Register

section Instance

universe u

theorem ClosedFamilyInstanceOriented.rhoWindow {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceOriented K R M δ εr Λz) (p : M.X) :
    (∃ r, 0 < r ∧ r < 2 * F.ρ p ∧
        (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p r).toReal ≤ R.later.scale.w * r ^ 3) ∧
      ∀ r, 0 < r → r ≤ F.ρ p / 2 →
        closedWPrime R.later.scale * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p r).toReal := by
  have hΛ := R.later.Λ_pos
  have hw := R.later.w_pos
  have hwc := R.later.w_lt_unitBall
  have hw'c : closedWPrime R.later.scale < 4 * Real.pi / 3 :=
    ((closedWPrime_lt_half R.later.scale hΛ hw).trans (by linarith)).trans hwc
  exact (Comparison.Volume.firstVolumeScale_window_iff (g := M.gX) (p := p) (ρ := F.ρ p) finrank_euclideanSpace_fin hw hwc
    (closedWPrime_pos R.later.scale hΛ hw) hw'c).mp (F.ρ_bounds p)

end Instance


end

section

theorem torWindowOne_of_numbers (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w w' : ℝ} (hw : 0 < w)
    (hwc : w < 4 * Real.pi / 3) (hw' : 0 < w') (hw'1 : w' < 729 / 1000)
    (hw'f : w' < Λ.L 2) (hN0 : 1 ≤ Λ.L 0) (hN1 : 1 ≤ Λ.L 1) (hvol : 4 * Λ.L 2 ≤ w)
    (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w / 2 < 1 ∧
      1 < 2 * Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w' := by
  have hw'c : w' < 4 * Real.pi / 3 := by
    have := Real.pi_gt_three
    linarith
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hf := Λ.pos 2
  refine (Comparison.Volume.firstVolumeScale_window_one_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := DifferentialGeometry.FlatTorus.torPi Λ x)
    finrank_euclideanSpace_fin hw hwc hw' hw'c).mpr ⟨⟨1, one_pos, by norm_num, ?_⟩, ?_⟩
  · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_toReal_le_slab Λ (DifferentialGeometry.FlatTorus.torPi Λ x) one_pos
    nlinarith
  · intro r hr hr2
    by_cases hrf : r ≤ Λ.L 2
    · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hr le_rfl (by linarith) (by linarith)
        (by linarith)
      have hr3 : 0 < r ^ 3 := by positivity
      nlinarith
    · have hrf' : Λ.L 2 ≤ r := (not_le.mp hrf).le
      have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hf hrf' (by linarith) (by linarith)
        (by linarith)
      have hr2' : 0 < r ^ 2 := by positivity
      have h1 : w' * r ≤ w' * (1 / 2) := mul_le_mul_of_nonneg_left hr2 hw'.le
      have h2 : w' * r < 729 / 1000 * Λ.L 2 := by linarith
      calc w' * r ^ 3 = (w' * r) * r ^ 2 := by ring
        _ < 729 / 1000 * Λ.L 2 * r ^ 2 := mul_lt_mul_of_pos_right h2 hr2'
        _ ≤ _ := h

theorem torWindow_right_fibre (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w' : ℝ} (hw' : 0 < w')
    (hw'c : w' < 4 * Real.pi / 3) (p : DifferentialGeometry.FlatTorus.Tor Λ)
    (hwin : 1 < 2 * Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w') : w' / 8 < Λ.L 2 := by
  have h1 := (Comparison.Volume.lt_firstVolumeScale_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := p) (c := 1 / 2)
    finrank_euclideanSpace_fin hw' hw'c).mp (by linarith) (1 / 2) (by norm_num) le_rfl
  have h2 := DifferentialGeometry.FlatTorus.ballVolume_torMetric_toReal_le_slab Λ p (r := 1 / 2) (by norm_num)
  nlinarith

theorem torWindow_left_fails (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w : ℝ} (hw : 0 < w)
    (hwc : w < 4 * Real.pi / 3) (hw7 : w ≤ 7 / 10) (hN0 : 2 ≤ Λ.L 0) (hN1 : 2 ≤ Λ.L 1)
    (hf : 11 / 4 * w ≤ Λ.L 2) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    ¬ (Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w / 2 < 1) := by
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hf0 := Λ.pos 2
  have hlt := (Comparison.Volume.lt_firstVolumeScale_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := DifferentialGeometry.FlatTorus.torPi Λ x)
    (c := 2) finrank_euclideanSpace_fin hw hwc).mpr ?_
  · intro h
    linarith
  · intro r hr hr2
    by_cases hrf : r ≤ Λ.L 2
    · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hr le_rfl (by linarith) (by linarith)
        (by linarith)
      have hr3 : 0 < r ^ 3 := by positivity
      nlinarith
    · have hrf' : Λ.L 2 ≤ r := (not_le.mp hrf).le
      have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hf0 hrf' (by linarith) (by linarith)
        (by linarith)
      have hr2' : 0 < r ^ 2 := by positivity
      have h1 : w * r ≤ w * 2 := mul_le_mul_of_nonneg_left hr2 hw.le
      have h2 : w * r < 729 / 1000 * Λ.L 2 := by linarith
      calc w * r ^ 3 = (w * r) * r ^ 2 := by ring
        _ < 729 / 1000 * Λ.L 2 * r ^ 2 := mul_lt_mul_of_pos_right h2 hr2'
        _ ≤ _ := h

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} {st : ClosedStage D}
  (L : ClosedStaticChoices D T st)

def torusRegularWindowPeriods (β₂ w : ℝ) (hβ₂ : 0 < β₂) (hw : 0 < w) : DifferentialGeometry.FlatTorus.LatticePeriods where
  L := ![(torRegSide β₂ : ℝ), (torRegSide β₂ : ℝ), min β₂ (w / 4)]
  pos := by
    have hN : (0 : ℝ) < torRegSide β₂ := Nat.cast_pos.mpr (torRegSide_pos hβ₂)
    intro i
    fin_cases i
    · exact hN
    · exact hN
    · exact lt_min hβ₂ (by positivity)

section Periods

variable {β₂ w : ℝ} (hβ₂ : 0 < β₂) (hw : 0 < w)

theorem torRegPeriodsF :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 0 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularWindowPeriods]

theorem torus_window_periods_second_axis_eq_side_length :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 1 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularWindowPeriods]

theorem torus_window_periods_third_axis_le_beta_two : (torusRegularWindowPeriods β₂ w hβ₂ hw).L 2 ≤ 1 * β₂ := by
  simp [torusRegularWindowPeriods]

theorem torRegPeriodsF_L2_eq :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 2 = min β₂ (w / 4) := by
  simp [torusRegularWindowPeriods]

theorem torRegPeriodsF_plane :
    8 * 1 / β₂ ≤ FlatTorus.planePeriod (torusRegularWindowPeriods β₂ w hβ₂ hw) := by
  simp only [FlatTorus.planePeriod, torusRegularWindowPeriods, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, min_self, mul_one]
  exact Nat.le_ceil _

end Periods

theorem ClosedStaticChoices.torWindowF (p : DifferentialGeometry.FlatTorus.Tor (torusRegularWindowPeriods L.excl.β₂ L.scale.w
    L.β₂_pos L.w_pos)) :
    Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularWindowPeriods L.excl.β₂ L.scale.w L.β₂_pos L.w_pos))
        p L.scale.w / 2 < 1 ∧
      1 < 2 * Comparison.Volume.firstVolumeScale
        (DifferentialGeometry.FlatTorus.torMetric (torusRegularWindowPeriods L.excl.β₂ L.scale.w L.β₂_pos L.w_pos)) p
        (closedWPrime L.scale) := by
  have hβ := L.β₂_pos
  have hβ1 : L.excl.β₂ < 1 := L.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw := L.w_pos
  have hwp := closedWPrime_pos L.scale L.Λ_pos hw
  have hsharp := L.wPrime_lt_w_beta2_cube
  have hcube := L.wPrime_lt_beta2_cube
  have hb3 : L.excl.β₂ ^ 3 < 1 := pow_lt_one₀ hβ.le hβ1 (by norm_num)
  have hf1 : closedWPrime L.scale < L.excl.β₂ := by
    have : L.excl.β₂ ^ 3 ≤ L.excl.β₂ := by nlinarith [sq_nonneg L.excl.β₂, mul_pos hβ hβ]
    have h36 : L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.excl.β₂ ^ 3 := by
      have : 0 ≤ L.excl.β₂ ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hf2 : closedWPrime L.scale < L.scale.w / 4 := by
    have h1 : L.scale.w * L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.scale.w / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hw (show 0 < L.excl.β₂ ^ 3 by positivity)]
    linarith
  have hN : (1 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 1 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  refine torWindowOne_of_numbers _ hw L.w_lt_unitBall hwp ?_ ?_ ?_ ?_ ?_ p
  · linarith
  · rw [torRegPeriodsF_L2_eq]
    exact lt_min hf1 hf2
  · rw [torRegPeriodsF]; linarith
  · rw [torus_window_periods_second_axis_eq_side_length]; linarith
  · rw [torRegPeriodsF_L2_eq]
    have := min_le_right L.excl.β₂ (L.scale.w / 4)
    linarith

theorem ClosedStaticChoices.torWindowOld_holds (hw4 : 4 * L.excl.β₂ ≤ L.scale.w)
    (p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods L.excl.β₂ L.β₂_pos)) :
    Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p L.scale.w / 2
        < 1 ∧
      1 < 2 * Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p
        (closedWPrime L.scale) := by
  have hβ := L.β₂_pos
  have hβ1 : L.excl.β₂ < 1 := L.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw := L.w_pos
  have hwp := closedWPrime_pos L.scale L.Λ_pos hw
  have hcube := L.wPrime_lt_beta2_cube
  have hb3 : L.excl.β₂ ^ 3 < 1 := pow_lt_one₀ hβ.le hβ1 (by norm_num)
  have hf1 : closedWPrime L.scale < L.excl.β₂ := by
    have : L.excl.β₂ ^ 3 ≤ L.excl.β₂ := by nlinarith [sq_nonneg L.excl.β₂, mul_pos hβ hβ]
    have h36 : L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.excl.β₂ ^ 3 := by
      have : 0 ≤ L.excl.β₂ ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hN : (1 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 1 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  refine torWindowOne_of_numbers _ hw L.w_lt_unitBall hwp ?_ ?_ ?_ ?_ ?_ p
  · linarith
  · simpa [torusRegularPeriods] using hf1
  · simpa [torusRegularPeriods] using hN
  · simpa [torusRegularPeriods] using hN
  · simpa [torusRegularPeriods] using hw4

theorem ClosedStaticChoices.torWindowOld_fails (hw3 : L.scale.w ≤ 3 / 10 * L.excl.β₂)
    (p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods L.excl.β₂ L.β₂_pos)) :
    ¬ (Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p L.scale.w / 2
        < 1) := by
  have hβ := L.β₂_pos
  have hβ6 : L.excl.β₂ < 1 / 10 ^ 6 := L.β₂_lt.trans_le (min_le_right _ _)
  have hN : (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 2 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]
      linarith only [hβ6]
    exact this.trans h8
  refine torWindow_left_fails _ L.w_pos L.w_lt_unitBall
    (by linarith only [hw3, hβ6]) ?_ ?_ ?_ p
  · change (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ)
    exact hN
  · change (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ)
    exact hN
  · simp only [torusRegularPeriods, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith only [hw3, hβ]

end Register

section Packets

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegPeriodsR : DifferentialGeometry.FlatTorus.LatticePeriods :=
  torusRegularWindowPeriods R.later.excl.β₂ R.later.scale.w R.later.β₂_pos R.later.w_pos

abbrev torRegTorusF : Type :=
  DifferentialGeometry.FlatTorus.Tor (torRegPeriodsR R)

def torusRegularWindowChartFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections (torRegTorusF R)
      (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R))
      (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz :=
  torusLocalChartFamily (torRegPeriodsR R) (R := 1) one_pos
    (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
    (by rw [R.β_two]; exact torus_window_periods_third_axis_le_beta_two R.later.β₂_pos R.later.w_pos)
    (by rw [R.β_two]; exact torRegPeriodsF_plane R.later.β₂_pos R.later.w_pos)
    (torRegSide R.later.excl.β₂) (torRegPeriodsF R.later.β₂_pos R.later.w_pos)
    (torus_window_periods_second_axis_eq_side_length R.later.β₂_pos R.later.w_pos) (R.torus_numbers hT hlc).2.2.1
    (R.torus_numbers hT hlc).2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.1
    (R.torus_numbers hT hlc).2.2.2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.2.2

include hT hlc in
theorem torusRegularWindow_volumeScale_and_nonempty_chartFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    (∀ p : torRegTorusF R,
      Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) p R.later.scale.w / 2 < 1 ∧
        1 < 2 * Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) p
          (closedWPrime R.later.scale)) ∧
      Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections (torRegTorusF R)
        (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
        (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R))
        (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
        R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
        R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
        R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
        R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
        Λz) :=
  ⟨fun p => R.later.torWindowF p, ⟨torusRegularWindowChartFamily R hT hlc Kf δ εr Λz⟩⟩

end Packets

theorem exists_register_torWindowOld_fails (D : ClosedEarlyData) (T : ClosedStaticThresholds D) :
    ∃ R : ClosedStaticRegister D T, ∀ p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos),
      ¬ (Comparison.Volume.firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)) p
        R.later.scale.w / 2 < 1) := by
  obtain ⟨st⟩ := exists_closedStage D
  obtain ⟨la, hla⟩ := exists_closedLater_smallW D T st
  exact ⟨⟨st, la⟩, fun p => la.torWindowOld_fails hla p⟩


end

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegModelF : Boundary.ClosedModel (torCarrier (torRegPeriodsR R))
    (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) :=
  torClosedModel (torRegPeriodsR R)

theorem torRegModelF_rhoBounds :
    ∀ p : (torRegModelF R).X,
      Comparison.Volume.firstVolumeScale (torRegModelF R).gX p R.later.scale.w / 2 < (1 : ℝ) ∧
        (1 : ℝ) < 2 * Comparison.Volume.firstVolumeScale (torRegModelF R).gX p (closedWPrime R.later.scale) :=
  ClosedStaticChoices.torWindowF R.later

def torusRegularWindowChartFamilyWithZeroSublevelTypes (Kf : ℕ) (δ εr Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorusF R) 3) :
    LocalChartFamilyWithZeroSublevelTypes (torRegTorusF R) (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R)) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      R.later.scale.Λ R.β R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ
      R.later.split.b R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε
      R.later.circle.γc R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz oM where
  toLocalChartFamilyWithZeroCurvatureAndEdgeSections := torusRegularWindowChartFamily R hT hlc Kf δ εr Λz
  weak_edge_density := fun p hp => absurd hp
    (torNotMemStratum (torRegPeriodsR R) one_pos
      (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
      (by rw [R.β_two]; exact torus_window_periods_third_axis_le_beta_two R.later.β₂_pos R.later.w_pos)
      (by rw [R.β_two]; exact torRegPeriodsF_plane R.later.β₂_pos R.later.w_pos)
      (R.torus_numbers hT hlc).2.2.1 (by decide) p)
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyF (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroSublevelTypes (torRegModelF R).X (torRegModelF R).gX
      (torRegModelF R).hmetric (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β
      R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
      (torRegModelF R).orientation :=
  torusRegularWindowChartFamilyWithZeroSublevelTypes R hT hlc Kf δ εr Λz (torRegModelF R).orientation

theorem torRegClosedFamilyF_selected (Kf : ℕ) (δ εr Λz : ℝ) :
    ∀ c (hc : c ∈ (torRegClosedFamilyF R hT hlc Kf δ εr Λz).zero.centres),
      ∃ s ∈ Icc R.later.split.T₀ R.later.split.V, ∃ hs : 0 < s,
        ((torRegClosedFamilyF R hT hlc Kf δ εr Λz).zero.zero c hc).radius = s * (1 : ℝ) ∧
          radialConeWitnessAt (torRegModelF R).gX Kf εr R.later.err.co.e₀ δ c (1 : ℝ) s one_pos
            hs :=
  fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyInstanceF (Kf : ℕ) (δ εr Λz : ℝ)
    (hwit : radialConeWitness (torRegModelF R).gX Kf R.later.scale.Λ R.later.scale.w εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V δ) :
    ClosedFamilyInstanceOriented Kf R (torRegModelF R) δ εr Λz :=
  ⟨fun _ => 1, fun _ => one_pos, torRegModelF_rhoBounds R,
    torRegClosedFamilyF R hT hlc Kf δ εr Λz, hwit,
    torRegClosedFamilyF_selected R hT hlc Kf δ εr Λz⟩

end Register


end DifferentialGeometry.Geometry.Collapse

