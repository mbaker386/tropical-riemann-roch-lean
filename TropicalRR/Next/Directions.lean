module
public import TropicalRR.Next.Arclength
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {x : X} {M : Model X} {c d e : Chart X}

omit [MetricSpace X] in
theorem germRefl (c : Chart X) : SameGerm c c := ⟨_,c.pos,le_rfl,le_rfl,fun _ _ => rfl⟩

omit [MetricSpace X] in
theorem germSymm (h : SameGerm c d) : SameGerm d c := by
  obtain ⟨r,a,b,k,f⟩ := h
  exact ⟨r,a,k,b,fun t ht => (f t ht).symm⟩

omit [MetricSpace X] in
theorem germTrans (h : SameGerm c d) (k : SameGerm d e) : SameGerm c e := by
  obtain ⟨r,a,b,_,f⟩ := h
  obtain ⟨s,l,_,u,g⟩ := k
  exact ⟨_,lt_min a l,(min_le_left _ _).trans b,(min_le_right _ _).trans u,
    fun t ht => (f t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩).trans
      (g t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩)⟩

theorem germEnd (m : x ∈ M.verts) {i j : M.EndAt x}
    (h : SameGerm (arm M i) (arm M j)) : i = j := by
  obtain ⟨r,p,H⟩ := rays M m
  obtain ⟨s,q,_,_,e⟩ := h
  exact rayInj H (lt_min p q) (min_le_left _ _) (e _ ⟨(lt_min p q).le,min_le_right _ _⟩)

theorem germFind (m : x ∈ M.verts) (d : Chart X) (h : Segment d) (z : d.src = x) :
    ∃ i : M.EndAt x, SameGerm d (arm M i) := by
  obtain ⟨_,p,H⟩ := rays M m
  exact onRay h z H p

theorem germIndex (m : x ∈ M.verts) {n : ℕ} {a : Fin n → Chart X}
    (H : Directions x a) :
    ∃ f : Fin n ≃ M.EndAt x, ∀ i, SameGerm (a i) (arm M (f i)) := by
  choose f hf using fun i => germFind m (a i) (H.1 i).1 (H.1 i).2
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact H.2.1 i j (germTrans (hf i) (germSymm (by rw [e]; exact hf j)))
    intro j
    obtain ⟨i,hi⟩ := H.2.2 _ (armSegment j) j.property
    exact ⟨i,germEnd m (germTrans (germSymm (hf i)) (germSymm hi))⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

theorem allEnds (m : x ∈ M.verts) :
    ∃ a : Fin (Nat.card (M.EndAt x)) → Chart X, Directions x a := by
  rw [Nat.card_eq_fintype_card]
  let f := (Fintype.equivFin (M.EndAt x)).symm
  refine ⟨fun i => arm M (f i),fun i => ⟨armSegment _,(f i).property⟩,
    fun _ _ h => f.injective (germEnd m h),?_⟩
  intro d h z
  obtain ⟨j,e⟩ := germFind m d h z
  obtain ⟨i,rfl⟩ := f.surjective j
  exact ⟨i,e⟩

theorem directionsNumber {n : ℕ} {a : Fin n → Chart X} (m : x ∈ M.verts)
    (H : Directions x a) : n = Nat.card (M.EndAt x) := by
  obtain ⟨f,_⟩ := germIndex m H
  simpa using Nat.card_congr f

theorem branchNumber (m : x ∈ M.verts) : Branch x ↔ 3 ≤ Nat.card (M.EndAt x) := by
  constructor
  · rintro ⟨a,h,k⟩
    choose f hf using fun i => germFind m (a i) (h i).1 (h i).2
    have inj : Function.Injective f := by
      intro i j e
      exact k i j (germTrans (hf i) (germSymm (by rw [e]; exact hf j)))
    simpa using Nat.card_le_card_of_injective f inj
  intro h
  obtain ⟨a,H⟩ := allEnds m
  let f := Fin.castLEEmb h
  exact ⟨a ∘ f,fun i => H.1 _,fun i j e => f.injective (H.2.1 _ _ e)⟩

theorem hasEnd (m : x ∈ M.verts) : Nonempty (M.EndAt x) := by
  obtain ⟨r,p,H⟩ := rays M m
  obtain ⟨i,_⟩ := (H.2.1 x).mp (Metric.mem_ball_self p)
  exact ⟨i⟩

end TropicalRR.Next
