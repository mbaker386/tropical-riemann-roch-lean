module
public import TropicalRR.Next.Propagation

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open Filter Topology
variable [MetricSpace X] {M : Model X} {D : Divisor X}

theorem finiteMin (x : M.Height) : ∃ v, ∀ w, x v ≤ x w := by
  obtain ⟨v,_,h⟩ := Finset.exists_min_image Finset.univ x
    ⟨M.start ⟨0,M.nonempty⟩,Finset.mem_univ _⟩
  exact ⟨v,fun w => h w (Finset.mem_univ _)⟩

theorem minBound (d : Supports M D) (t : M.Height) {f : RationalFunction X} (s : FiniteSection D f)
    {v : M.Vertex} (h : ∀ w : M.Vertex, f.val v.val - t v ≤ f.val w.val - t w) :
    (D + principal f) v.val < b M D t v.val := by
  let x : M.Height := fun i => f.val i.val
  apply lt_of_lt_of_le _ (minCompare (x := x) D h)
  have q := (extension M D d x).2.2.2 f s (fun _ => rfl) v
  rw [defectAt]
  omega

theorem failsCover (d : Supports M D) (a : EmptySystem D) (x : M.Height) :
    ∃ v, x ∈ failsAt M D v := by
  by_contra h
  have p : ∀ v : M.Vertex, ceilingSum M x v ≤ D v.val :=
    fun v => le_of_not_gt fun u => h ⟨v,u⟩
  obtain ⟨f,s,_⟩ := (extension M D d x).1.mpr p
  exact a ⟨f,s⟩

theorem commonFailure (d : Supports M D) (a : EmptySystem D) :
    ∃ t : M.Height, ∀ v, t ∈ failsAt M D v := by
  let _ : Nonempty M.Vertex := ⟨M.start ⟨0,M.nonempty⟩⟩
  obtain ⟨z,j,b⟩ := monotoneCovers (failsAt M D) (failsOpen D) (failsCover d a) (failsUp M D)
  obtain ⟨v,u⟩ := fixedIndex (admissible M D) b
  have pos (w : M.Vertex) : ∃ x ∈ admissible M D, 0 < x w := by
    exact acrossPath (D := D) (M.connected _ v.property _ w.property) (fun _ => u) w.property 0
  obtain ⟨x,h,p⟩ := positiveMaximum (admissible M D) z j pos
  exact ⟨x,fun w => h.2 w (p w)⟩

theorem empty_iff_exists_generic_nonpositive :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D : Divisor X), Supports M D →
    (EmptySystem D ↔ ∃ t : M.Height, Generic M t ∧ b M D t ≤ 0) := by
  intro X _ M D d
  constructor
  · intro a
    obtain ⟨t,h⟩ := commonFailure d a
    have u : {x | ∀ v, x ∈ failsAt M D v} ∈ 𝓝 t :=
      eventually_all.mpr fun v => (failsOpen D v).mem_nhds (h v)
    obtain ⟨y,k,g⟩ := genericNear t u
    refine ⟨y,g,fun x => ?_⟩
    by_cases m : x ∈ M.verts
    · exact (failsIff D).mp (k ⟨x,m⟩)
    exact (defectOff D y m).le
  rintro ⟨t,_,n⟩ ⟨f,s⟩
  obtain ⟨v,h⟩ := finiteMin (M := M) (fun i => f.val i.val - t i)
  exact (minBound d t s (v := v) h).not_ge (le_trans (n v.val) (s v.val))

end TropicalRR.Next
