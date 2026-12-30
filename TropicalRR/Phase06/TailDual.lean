module
public import TropicalRR.Phase06.TailEquiv
public import TropicalRR.Phase06.Contributors

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable {Y : Type v} [MetricSpace X] [MetricSpace Y] {a l : Chart Y} {c : Chart X}

theorem sectionDualOnPoints (g : IsMetricGraph X) (D : Divisor X) :
    h1 (canonical g - D) = h0 D ∧
    ∃ R : Submodule T (X → T), (R : Set _) = H0 D ∧
      ∃ B : H1 (canonical g - D) ≃ₗ[T] Dual R,
        ∀ x, B (pointClass (canonical g - D) x) = evaluation R x := by
  obtain ⟨d,R,e,_,_,_,_,_,_,B,_,_,_,_,_,v,_⟩ := serreDuality g (canonical g - D)
  rw [sub_sub_cancel] at d e
  exact ⟨d,R,e,B,v⟩

theorem intervalDistinct (g : IsMetricGraph X) (p : UnitInterval c) :
    Function.Injective (pointClass (canonical g - point c.src)) := by
  obtain ⟨z,v,m⟩ := coordSection g p
  obtain ⟨F,w⟩ := sectionFunctional g m
  intro x y e
  obtain ⟨s,hs,rfl⟩ := coverInterval p x
  obtain ⟨t,ht,rfl⟩ := coverInterval p y
  have l := congrArg F e
  rw [w,w,v _ hs,v _ ht] at l
  exact congrArg c.run (scalarInj l)

theorem repeatClasses (g : IsMetricGraph X) (p : UnitInterval c) (q : TailAndCircle a l)
    {D : Divisor Y} (ψ : H1 D ≃ₗ[T] H1 (canonical g - point c.src))
    (u : ∀ t ∈ c.dom, ψ (pointClass D (a.run t)) = pointClass (canonical g - point c.src) (c.run t))
    (v : ∀ x ∈ l.closedArc, ψ (pointClass D x) = pointClass (canonical g - point c.src) c.dst) :
    ψ '' range (pointClass D) = range (pointClass (canonical g - point c.src)) ∧
    (∀ x, pointClass D x = pointClass D a.dst ↔ x ∈ l.closedArc) ∧
    ∃ x ∈ l.closedArc, x ≠ a.dst ∧ pointClass D x = pointClass D a.dst := by
  have e := commonDomain p q
  have w : a.dst ∈ l.closedArc := ⟨_,zeroDom _,q.2.2.1⟩
  have r (x) (h : x ∈ l.closedArc) : pointClass D x = pointClass D a.dst :=
    ψ.injective ((v x h).trans (v _ w).symm)
  refine ⟨?_,fun x => ⟨?_,r x⟩,?_⟩
  · ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      rcases tailCover (tailShape q) x with ⟨t,b,rfl⟩|b
      · exact ⟨_,(u _ (e.symm ▸ b)).symm⟩
      exact ⟨_,(v x b).symm⟩
    rintro ⟨x,rfl⟩
    obtain ⟨t,b,rfl⟩ := coverInterval p x
    exact ⟨_,⟨_,rfl⟩,u t b⟩
  · intro b
    rcases tailCover (tailShape q) x with ⟨t,d,rfl⟩|d
    · have dt : t ∈ c.dom := e.symm ▸ d
      have k := intervalDistinct g p ((u t dt).symm.trans ((congrArg ψ b).trans (v _ w)))
      have eq := (p.1.1 dt (lenDom _) k).trans (p.2.1.trans q.2.1.symm)
      rw [eq]
      exact w
    exact d
  have o : l.run (l.len/2) ∈ l.openArc := ⟨_,midInt _,rfl⟩
  exact ⟨_,openInClosed _ o,circleOff (tailShape q) o,r _ (openInClosed _ o)⟩

theorem lollipop :
  ∀ {Z : Type u} {W : Type v} [MetricSpace Z] [MetricSpace W]
    (g : IsMetricGraph Z) (h : IsMetricGraph W) (c : Chart Z) (a l : Chart W),
    UnitInterval c → TailAndCircle a l →
    let D := point c.src
    let E := point a.src
    rank E = 0 ∧ h0 E = 1 ∧ h1 (canonical g - D) = 2 ∧ h1 (canonical h - E) = 1 ∧
    (∀ s ∈ H0 E, ∀ x ∈ l.closedArc, s x = s a.dst) ∧
    (∃ (R : Submodule T (Z → T)) (S : Submodule T (W → T)),
      (R : Set (Z → T)) = H0 D ∧ (S : Set (W → T)) = H0 E ∧
      ∃ φ : R ≃ₗ[T] S, ∀ f, (∀ t ∈ c.dom, (φ f).val (a.run t) = f.val (c.run t)) ∧
        ∀ x ∈ l.closedArc, (φ f).val x = f.val c.dst) ∧
    ∃ ψ : H1 (canonical h - E) ≃ₗ[T] H1 (canonical g - D),
      (∀ t ∈ c.dom, ψ (pointClass (canonical h - E) (a.run t)) =
        pointClass (canonical g - D) (c.run t)) ∧
      ∀ x ∈ l.closedArc, ψ (pointClass (canonical h - E) x) = pointClass (canonical g - D) c.dst := by
  intro Z W _ _ g h c a l p q D E
  obtain ⟨d,R,r,B,b⟩ := sectionDualOnPoints g D
  obtain ⟨e,S,s,F,f⟩ := sectionDualOnPoints h E
  obtain ⟨φ,v⟩ := tailEquiv g h p q r s
  let ψ := F.trans (φ.dualMap.trans B.symm)
  have maps (x : W) (y : Z) (k : ∀ u : R, (φ u).val x = u.val y) :
      ψ (pointClass (canonical h - E) x) = pointClass (canonical g - D) y := by
    apply B.injective
    change B (B.symm (φ.dualMap (F _))) = B _
    rw [B.apply_symm_apply,f,b]
    exact LinearMap.ext k
  have u (t) (ht : t ∈ c.dom) := maps _ _ (fun i => (v i).1 t ht)
  have w (x) (hx : x ∈ l.closedArc) := maps _ _ (fun i => (v i).2 x hx)
  have k := repeatClasses g p q ψ u w
  exact ⟨tailRank h q,tailDimension h q,d.trans (directUnitDimension g p),
    e.trans (tailDimension h q),circleValue h q,⟨R,S,r,s,φ,v⟩,
    ψ,u,fun x hx => (congrArg ψ ((k.2.1 x).mpr hx)).trans
      (w _ ⟨_,zeroDom _,q.2.2.1⟩)⟩

end TropicalRR.After036
