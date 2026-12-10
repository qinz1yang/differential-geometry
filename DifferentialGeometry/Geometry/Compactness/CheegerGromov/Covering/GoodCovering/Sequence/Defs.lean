module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Topology.MetricSpace.OrderedNet

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence


open Filter _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable def seqCenter (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (k α : Nat) :
    Option ((X.obj k).M) :=
  letI : MetricSpace (X.obj k).M := (P k).ms
  haveI : ProperSpace (X.obj k).M := (P k).proper
  Metric.OrderedNet.netCenter (X.obj k).basepoint (hd.lambda D) (hd.lambda_continuous D) α

noncomputable def seqRadius (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (k α : Nat) : Real :=
  letI : MetricSpace (X.obj k).M := (P k).ms
  haveI : ProperSpace (X.obj k).M := (P k).proper
  Metric.OrderedNet.netRadius (X.obj k).basepoint (hd.lambda D) (hd.lambda_continuous D) α

structure NetLimitData (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) where
  φ : Nat → Nat
  φ_mono : StrictMono φ
  alive : Nat → Bool
  alive_eventually : ∀ α : Nat,
    ∀ᶠ k in atTop, (seqCenter hd D P (φ k) α).isSome = alive α
  rInf : Nat → Real
  rInf_mem : ∀ α : Nat, rInf α ∈ Set.Icc (0 : Real) (2 * hd.lambda D 0 * (α : Real))
  tendsto : ∀ α : Nat,
    Tendsto (fun k => seqRadius hd D P (φ k) α) atTop (𝓝 (rInf α))

namespace NetLimitData

def subseq {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) {ψ : Nat -> Nat} (hψ : StrictMono ψ) :
    NetLimitData hd D P where
  φ := L.φ ∘ ψ
  φ_mono := L.φ_mono.comp hψ
  alive := L.alive
  alive_eventually := by
    intro α
    exact hψ.tendsto_atTop.eventually (L.alive_eventually α)
  rInf := L.rInf
  rInf_mem := L.rInf_mem
  tendsto := by
    intro α
    change Tendsto ((fun k => seqRadius hd D P (L.φ k) α) ∘ ψ)
      atTop (nhds (L.rInf α))
    exact (L.tendsto α).comp hψ.tendsto_atTop

end NetLimitData

noncomputable def NetLimitData.lamInf {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)} (L : NetLimitData hd D P)
    (α : Nat) : Real :=
  hd.lambda D (L.rInf α)

def BInter (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (lamInf : Nat → Real)
    (α β k : Nat) : Prop :=
  ∃ x y : (X.obj k).M,
    seqCenter hd D P k α = some x ∧ seqCenter hd D P k β = some y ∧
    (letI : MetricSpace (X.obj k).M := (P k).ms
     ¬ Disjoint (Metric.ball x (5 * lamInf α)) (Metric.ball y (5 * lamInf β)))


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence
