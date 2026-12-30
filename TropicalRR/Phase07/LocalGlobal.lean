module
public import TropicalRR.Phase07.LocalPieces

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 Geo Filter Topology
variable [MetricSpace X] {D : Divisor X}

theorem zeroPatch (S : Star D) (s : X → T) (h : S.restrict s ∈ S.regular)
    (x : X) (hx : x ∈ S.region) : s x = 0 ↔ s S.center = 0 := by
  have w (y : X) (hy : y ∈ S.region) : S.restrict s ⟨y,hy⟩ = s y := rfl
  rw [← w _ hx,← w _ (centerIn S)]
  rcases h with e|⟨f,m,_,_,e⟩
  · rw [e]
    exact iff_of_true rfl rfl
  rw [e]
  exact iff_of_false (scalarNe _) (scalarNe _)

theorem realLocal (S : Star D) (f : X → ℝ) (h : S.restrict (tropicalize f) ∈ S.regular) :
    ∃ m, S.localData f m ∧ (∑ i, m i) ≤ D S.center := by
  rcases h with z|⟨g,m,p,k,e⟩
  · exact (scalarNe _ (congrFun z ⟨_,centerIn S⟩)).elim
  have w (i) (t) (ht : t ∈ (S.arm i).dom) : f ((S.arm i).run t) = g ((S.arm i).run t) :=
    scalarInj (congrFun e ⟨_,i,t,ht,rfl⟩)
  refine ⟨m,fun i => ?_,k⟩
  obtain ⟨⟨r,u,b,a⟩,l,c⟩ := p i
  have eq : EqOn (g ∘ (S.arm i).run) (f ∘ (S.arm i).run) (S.arm i).dom :=
    fun t ht => (w i t ht).symm
  refine ⟨⟨r,u,b,?_⟩,plCongr l eq.symm,?_⟩
  · intro t ht
    rw [w i t ⟨ht.1,ht.2.trans b⟩,a t ht,Chart.src,w i _ (zeroDom _)]
  refine ⟨c.1,?_⟩
  intro x hx y hy t s ht hs e
  rw [← eq hx,← eq hy,← eq (c.1 hx hy ht hs e)]
  exact c.2 hx hy ht hs e

theorem finiteLocal (g : IsMetricGraph X) (f : X → ℝ)
    (h : ∀ x : X, ∃ S : Star D, S.center = x ∧ S.restrict (tropicalize f) ∈ S.regular) :
    tropicalize f ∈ H0 D := by
  have germs (c : Chart X) (hc : Segment c) : ∃ m, HasOutgoing f c m := by
    obtain ⟨S,w,k⟩ := h c.src
    obtain ⟨i,hi⟩ := S.directions.2.2 c hc w.symm
    obtain ⟨m,l,_⟩ := realLocal S f k
    exact ⟨_,outgoingRestrict (germSymm hi) (l i).1⟩
  let M := g.some
  let F : RationalFunction X := ⟨f,assemble M (fun i => finiteGerms germs (edgeSegment M i))⟩
  refine .inr ⟨F,?_,rfl⟩
  intro x
  obtain ⟨S,rfl,k⟩ := h x
  obtain ⟨m,l,b⟩ := realLocal S f k
  obtain ⟨n,o,e⟩ := principalDirs F _ S.directions
  have r : n = m := funext fun i => outUnique (o i) (l i).1
  change 0 ≤ (D + principal F) S.center
  rw [Finsupp.add_apply,e,r]
  omega

theorem globalFromLocal :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (E : Divisor X) (f : X → T),
    f ∈ H0 E ↔ ∀ y, ∃ S : Star E, S.center = y ∧
      S.region ∈ nhds y ∧ S.restrict f ∈ S.regular := by
  intro Y _ g E s
  constructor
  · intro hs y
    obtain ⟨S,w,inS⟩ := centralStar g E y
    exact ⟨S,w,mem_interior_iff_mem_nhds.mp inS,restrictSection g s hs S⟩
  intro h
  let _ := connectedModel g.some
  let Z := {x | s x = 0}
  have same (x : Y) : ∀ᶠ y in 𝓝 x, s y = 0 ↔ s x = 0 := by
    obtain ⟨S,rfl,n,k⟩ := h x
    exact Filter.mem_of_superset n fun y hy => zeroPatch S s k y hy
  have openZ : IsOpen Z := isOpen_iff_mem_nhds.mpr fun x hx =>
    (same x).mono fun _ e => e.mpr hx
  have openC : IsOpen Zᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (same x).mono fun _ e => fun k => hx (e.mp k)
  rcases isClopen_iff.mp (show IsClopen Z from ⟨isOpen_compl_iff.mp openC,openZ⟩) with e|e
  · have val (x : Y) : ∃ b, s x = scalar b := by
      rcases scalarCases (s x) with z|a
      · exact (show x ∉ Z by rw [e]; simp) z |>.elim
      exact a
    choose f hf using val
    have eq : s = tropicalize f := funext hf
    subst s
    apply finiteLocal g f
    intro x
    obtain ⟨S,a,_,k⟩ := h x
    exact ⟨S,a,k⟩
  exact .inl (funext fun x => show x ∈ Z by rw [e]; trivial)

end TropicalRR.After044
