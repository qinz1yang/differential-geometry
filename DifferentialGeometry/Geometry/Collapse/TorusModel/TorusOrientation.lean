module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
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

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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

theorem isOpen_torChartPre (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    IsOpen (DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source) :=
  (chartAt E3 p).open_source.preimage (DifferentialGeometry.FlatTorus.contMDiff_torPi Λ).continuous

theorem continuousOn_torChartDeriv (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    ContinuousOn (fun z => (torChartDeriv Λ p z : E3 →L[ℝ] E3))
      (DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source) := by
  have hφ : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (extChartAt 𝓘(ℝ, E3) p ∘ DifferentialGeometry.FlatTorus.torPi Λ)
      (DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source) :=
    (contMDiffOn_extChartAt).comp (DifferentialGeometry.FlatTorus.contMDiff_torPi Λ).contMDiffOn (fun _ hz => hz)
  have hd := (contMDiffOn_iff_contDiffOn.mp hφ).continuousOn_fderiv_of_isOpen
    (isOpen_torChartPre Λ p) (by simp)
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
    DifferentialGeometry.VectorBundle.map_orientation_trans]
  simp only [torChartDeriv, hz, ↓reduceDIte]
  rfl

attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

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
    have hG := (DifferentialGeometry.VectorBundle.continuousOn_orientation_transport
      (n := Module.finrank ℝ E3) rfl (torChartDeriv Λ p)
      (continuousOn_torChartDeriv Λ p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ e3Orientation⟩)
    have hGx := (hG.continuousAt ((isOpen_torChartPre Λ p).mem_nhds hxO))
      ((isOpen_discrete {o₁}).mem_nhds rfl)
    have hW : {z | Orientation.map (Fin (Module.finrank ℝ E3))
        (torChartDeriv Λ p z).toLinearEquiv e3Orientation = o₁} ∩
        DifferentialGeometry.FlatTorus.torPi Λ ⁻¹' (chartAt E3 p).source ∈ 𝓝 (torLift Λ x) :=
      Filter.inter_mem hGx ((isOpen_torChartPre Λ p).mem_nhds hxO)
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

end DifferentialGeometry.Geometry.Collapse
