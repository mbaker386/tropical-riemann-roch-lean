module
public import TropicalRR.Phase06.TailForms
public import TropicalRR.Phase06.Delete

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {a l : Chart X}

theorem shiftedChip (g : IsMetricGraph X) {p y : X} {k : RationalFunction X}
    (e : point p + principal k = point y) (d : ℝ) :
    tropicalize (fun x => k.val x + d) ∈ H0 (point p) := by
  obtain ⟨r,u,v⟩ := rationalConst g d
  obtain ⟨f,b,w⟩ := rationalAdd k r
  refine .inr ⟨f,?_,?_⟩
  · rw [FiniteSection,w,v,add_zero,e]
    exact pointNonneg _
  funext x
  simp only [tropicalize,b,Pi.add_apply,u]

theorem agreeOnTail (g : IsMetricGraph X) (h : TailAndCircle a l)
    {f j : X → T} (m : f ∈ H0 (point a.src)) (n : j ∈ H0 (point a.src))
    (e : ∀ t ∈ a.dom, f (a.run t) = j (a.run t)) : f = j := by
  funext x
  rcases tailCover (tailShape h) x with ⟨t,p,rfl⟩|q
  · exact e _ p
  rw [circleValue g h _ m _ q,circleValue g h _ n _ q]
  exact e _ (lenDom a)

variable {Y : Type v} [MetricSpace Y] {c : Chart Y}

theorem commonDomain (p : UnitInterval c) (q : TailAndCircle a l) : c.dom = a.dom := by
  rw [Chart.dom,Chart.dom,p.2.1,q.2.1]

theorem pullSection (g : IsMetricGraph Y) (h : IsMetricGraph X)
    (p : UnitInterval c) (q : TailAndCircle a l) {z : X → ℝ}
    (v : ∀ t ∈ a.dom, z (a.run t) = t) (w : ∀ x ∈ l.closedArc, z x = a.len)
    {f : Y → T} (m : f ∈ H0 (point c.src)) :
    (fun x => f (c.run (z x))) ∈ H0 (point a.src) := by
  rcases m with rfl|⟨k,b,rfl⟩
  · exact .inl rfl
  obtain ⟨s,d,e,_⟩ := unitForm g p b
  have E := commonDomain p q
  obtain ⟨j,r,i⟩ := tailChips h q s (E ▸ d)
  have u := shiftedChip h i (k.val c.src)
  suffices (fun x => tropicalize k.val (c.run (z x))) =
      tropicalize (fun x => j.val x + k.val c.src) by rw [this]; exact u
  funext x
  have y (t) (ht : t ∈ a.dom) :
      tropicalize k.val (c.run (z (a.run t))) = tropicalize (fun x => j.val x + k.val c.src) (a.run t) := by
    rw [v _ ht,tropicalize,tropicalize,r _ ht,e _ (E.symm ▸ ht)]
  rcases tailCover (tailShape q) x with ⟨t,ht,rfl⟩|o
  · exact y t ht
  rw [circleValue h q _ u _ o,w _ o,← v _ (lenDom a)]
  exact y _ (lenDom a)

theorem tailEquiv (g : IsMetricGraph Y) (h : IsMetricGraph X)
    (p : UnitInterval c) (q : TailAndCircle a l) {R : Submodule T (Y → T)}
    {S : Submodule T (X → T)} (r : (R : Set _) = H0 (point c.src))
    (s : (S : Set _) = H0 (point a.src)) :
    ∃ φ : R ≃ₗ[T] S, ∀ f, (∀ t ∈ c.dom, (φ f).val (a.run t) = f.val (c.run t)) ∧
      ∀ x ∈ l.closedArc, (φ f).val x = f.val c.dst := by
  obtain ⟨z,_,v,w⟩ := retractTail (tailShape q)
  let F : R →ₗ[T] S := {
    toFun := fun f => ⟨_,s.symm.subset (pullSection g h p q v w (r.subset f.property))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have E := commonDomain p q
  have a₁ (f : R) (t) (ht : t ∈ c.dom) : (F f).val (a.run t) = f.val (c.run t) :=
    congrArg (fun t => f.val (c.run t)) (v t (E ▸ ht))
  have inject : Function.Injective F := by
    intro f j e
    apply Subtype.ext
    funext x
    obtain ⟨t,u,rfl⟩ := coverInterval p x
    rw [← a₁ f t u,← a₁ j t u,e]
  have onto : Function.Surjective F := by
    intro y
    have n := s.subset y.property
    rcases n with b|⟨k,m,e⟩
    · exact ⟨0,Subtype.ext b.symm⟩
    obtain ⟨u,d,i⟩ := tailForm h q m
    obtain ⟨j,b,o⟩ := unitChips g p u (E.symm ▸ d)
    let f : R := ⟨_,r.symm.subset (shiftedChip g o (k.val a.src))⟩
    refine ⟨f,Subtype.ext (agreeOnTail h q (s.subset (F f).property) (s.subset y.property) ?_)⟩
    intro t ht
    have p' : t ∈ c.dom := E.symm ▸ ht
    rw [a₁ _ t p',← e]
    change scalar (j.val (c.run t) + k.val a.src) = scalar (k.val (a.run t))
    rw [b t p',i t ht]
  refine ⟨LinearEquiv.ofBijective F ⟨inject,onto⟩,fun f => ⟨a₁ f,fun x hx => ?_⟩⟩
  exact congrArg (fun t => f.val (c.run t)) ((w x hx).trans (q.2.1.trans p.2.1.symm))

end TropicalRR.After036
