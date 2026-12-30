module
public import TropicalRR.Phase05.Parameters

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo Filter
open scoped UniformConvergence Topology

theorem closedAll {Y : Type u} [TopologicalSpace Y] {I : Sort v} {P : Y → I → Prop}
    (h : ∀ i, IsClosed {y | P y i}) : IsClosed {y | ∀ i, P y i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

variable [MetricSpace X] (M : Model X) (D : Divisor X) (q : X)

def compatible : Set (Params M (budget D) q) :=
  {w | (∀ e s, s ∈ (M.edge e).dom → UniformFun.toFun (readSection M (budget D) q w)
        ((M.edge e).run s) = edgeRead M (budget D) q w e s) ∧
    UniformFun.toFun (readSection M (budget D) q w) q = 0 ∧
    Effective (D + totalDiv M (budget D) q w)}

theorem parametersCompact : IsCompact (compatible M D q) := by
  have eff : IsClosed {w | Effective (D + totalDiv M (budget D) q w)} := by
    simp only [effectiveTests,map_add]
    apply closedAll
    intro h
    apply closedAll
    intro c
    apply closedAll
    intro _
    exact isClosed_le continuous_const (continuous_const.add (totalContinuous M _ q h c))
  apply IsClosed.isCompact
  refine IsClosed.inter ?_ (IsClosed.inter ?_ eff)
  · apply closedAll
    intro e
    apply closedAll
    intro s
    apply closedAll
    intro _
    exact isClosed_eq ((valueContinuous _).comp (readContinuous M _ q)) (edgeReadCont M _ q e s)
  exact isClosed_eq ((valueContinuous q).comp (readContinuous M _ q)) continuous_const

theorem compatibleGives (w : ↥(compatible M D q)) :
    ∃ f : RationalFunction X, FiniteSection D f ∧ f.val q = 0 ∧
      UniformFun.ofFun f.val = readSection M (budget D) q w.val ∧
      principal f = totalDiv M (budget D) q w.val := by
  obtain ⟨f,v,h⟩ := decodeSection (M := M) (N := budget D) (fun e => (w.val.1 e).val)
    (fun e j => (w.val.2 e j).val) (fun e j => (w.val.2 e j).property)
    (UniformFun.toFun (readSection M (budget D) q w.val)) w.property.1
  refine ⟨f,?_,by rw [v]; exact w.property.2.1,by rw [v]; rfl,h⟩
  rw [FiniteSection,h]
  exact w.property.2.2

def decodeMap (w : ↥(compatible M D q)) : ↥(normalized D (H0 D) q) :=
  ⟨readSection M (budget D) q w.val,by
    obtain ⟨f,h,a,b,_⟩ := compatibleGives M D q w
    exact ⟨f,h,.inr ⟨f,h,rfl⟩,a,b⟩⟩

theorem decodeContinuous : Continuous (decodeMap M D q) :=
  ((readContinuous M (budget D) q).comp continuous_subtype_val).subtype_mk _

theorem decodeOnto (sup : Supports M D) : Function.Surjective (decodeMap M D q) := by
  rintro ⟨_,f,h,_,z,rfl⟩
  obtain ⟨t,ht,u,p⟩ := encodeSection h sup
  have bound (e : M.Edge) : f.val (M.edge e).src ∈
      Icc (-radius M (budget D) q e) (radius M (budget D) q e) := by
    have k := slopeLipschitz ⟨M⟩ D f h (M.edge e).src q
    rw [z,sub_zero,← budgetEq,Int.cast_natCast] at k
    exact abs_le.mp k
  let w : Params M (budget D) q :=
    ⟨fun e => ⟨_,bound e⟩,fun e j => ⟨_,ht e j⟩⟩
  have eq : readSection M (budget D) q w = UniformFun.ofFun f.val := by
    apply UniformFun.toFun.injective
    funext x
    have v := u (locator M x) _ (locate M x).1
    rw [(locate M x).2] at v
    exact v.symm
  have a : w ∈ compatible M D q := by
    refine ⟨fun e s hs => ?_,?_,?_⟩
    · rw [eq]; exact u e s hs
    · rw [eq]; exact z
    change Effective (D + ∑ e, slotDiv (M.edge e) (budget D) (t e))
    rw [← p]
    exact h
  exact ⟨⟨w,a⟩,Subtype.ext eq⟩

theorem normCompact (g : IsMetricGraph X) : IsCompact (normalized D (H0 D) q) := by
  obtain ⟨M,_,_,_,s,_⟩ := supportingRefinement (Classical.choice g) D (point q) 0
  let _ := isCompact_iff_compactSpace.mp (parametersCompact M D q)
  have a := isCompact_range (continuous_subtype_val.comp (decodeContinuous M D q))
  rwa [Set.range_comp,(decodeOnto M D q s).range_eq,image_univ,Subtype.range_coe] at a

def chips (u : X →ᵤ ℝ) : Divisor X :=
  if h : IsRational (UniformFun.toFun u) then D + principal ⟨_,h⟩ else 0

theorem chipsEq (f : RationalFunction X) :
    chips D (UniformFun.ofFun f.val) = D + principal f := by
  unfold chips
  split
  · rfl
  rename_i n
  exact (n f.property).elim

theorem weakContinuous (g : IsMetricGraph X) (h : X → ℝ) (c : Continuous h) :
    Continuous (fun w : ↥(normalized D (H0 D) q) => pair h (chips D w.val)) := by
  obtain ⟨M,_,_,_,s,_⟩ := supportingRefinement (Classical.choice g) D (point q) 0
  let _ := isCompact_iff_compactSpace.mp (parametersCompact M D q)
  have a := decodeContinuous M D q
  apply (a.isClosedMap.isQuotientMap a (decodeOnto M D q s)).continuous_iff.mpr
  refine ((show Continuous (fun _ : ↥(compatible M D q) => pair h D) from continuous_const).add ((totalContinuous M (budget D) q h c).comp
    (continuous_subtype_val (p := (· ∈ compatible M D q))))).congr ?_
  intro w
  obtain ⟨f,_,_,v,p⟩ := compatibleGives M D q w
  change pair h D + pair h (totalDiv M (budget D) q w.val) =
    pair h (chips D (readSection M (budget D) q w.val))
  rw [← v,chipsEq,map_add,p]

end TropicalRR.After026
