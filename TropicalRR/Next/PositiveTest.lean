module
public import TropicalRR.Next.EdgeCost
public import TropicalRR.Next.Selection

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D : Divisor X}

theorem genericTest (d : Supports M D) (t : M.Height) (h : Generic M t) :
    Test D (positivePart (b M D t)) := by
  obtain ⟨a,e,w⟩ := (defectThreshold M D d t).2.1
  exact ⟨a,(empty_iff_exists_generic_nonpositive _ _ (supportSub d e)).mpr ⟨t,h,w⟩⟩

theorem belowTest (d : Supports M D) {E : Divisor X} (a : Test D E) :
    ∃ t, Generic M t ∧ degree (positivePart (b M D t)) ≤ degree E := by
  obtain ⟨N,_,h,_,p,q,_⟩ := supportingRefinement M D E 0
  obtain ⟨x,g,w⟩ := testHeight p q a
  obtain ⟨y,_,_,le,r⟩ := moveDefectToVertices M N h D p x g
  obtain ⟨s,v⟩ := r d
  refine ⟨_,s,?_⟩
  rw [v]
  exact le.trans (degreeMono (sup_le w a.1))

theorem positiveTest :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D : Divisor X), Supports M D →
    (∀ t, Generic M t → Test D (positivePart (b M D t))) ∧
    (∃ t, Generic M t ∧ MinTest D (positivePart (b M D t))) := by
  intro X _ M D d
  obtain ⟨E,h,_⟩ := testAttained ⟨M⟩ D
  obtain ⟨t,g,le⟩ := belowTest d h.1
  exact ⟨genericTest d,t,g,genericTest d t g,fun F w => le.trans (h.2 F w)⟩

theorem heightMinimum (d : Supports M D) :
    ∃ t, IsMinimum M (fun s => degree (positivePart (b M D s))) t ∧
      degree (positivePart (b M D t)) = (tau D : ℤ) := by
  obtain ⟨all,t,g,w⟩ := positiveTest M D d
  obtain ⟨E,a,k⟩ := testAttained ⟨M⟩ D
  exact ⟨t,⟨g,fun s h => w.2 _ (all s h)⟩,
    (le_antisymm (w.2 E a.1) (a.2 _ w.1)).trans k⟩

end TropicalRR.Next
