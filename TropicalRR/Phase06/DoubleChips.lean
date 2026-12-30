module
public import TropicalRR.Phase06.PointSpan
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {c : Chart X} {z : X → ℝ}

theorem threeProfiles (g : IsMetricGraph X) {p : X} (m : tropicalize z ∈ H0 (point p)) :
    tropicalize (fun _ => 0) ∈ H0 (point p + point p) ∧
    tropicalize z ∈ H0 (point p + point p) ∧
    tropicalize (fun x => 2*z x) ∈ H0 (point p + point p) := by
  refine ⟨zeroMember g (add_nonneg (pointNonneg _) (pointNonneg _)),?_,?_⟩
  · have k := timesSection (zeroMember g (pointNonneg p)) m
    simp only [tropicalize,scalarProd,zero_add] at k
    exact k
  have k := timesSection m m
  simp only [tropicalize,scalarProd] at k
  simp only [two_mul]
  exact k

theorem doubleForm (g : IsMetricGraph X) (h : UnitInterval c) {f : RationalFunction X}
    (m : FiniteSection (point c.src + point c.src) f) :
    ∃ s r a : ℝ, s ∈ c.dom ∧ r ∈ c.dom ∧
      ∀ t ∈ c.dom, f.val (c.run t) = min t s + min t r + a := by
  obtain ⟨p,e⟩ := enumerate (k := 2) m
    (by rw [degreeAdd,degreeAdd,principalDegree,pointDegree]; decide)
  rw [Fin.sum_univ_two] at e
  obtain ⟨s,hs,u⟩ := coverInterval h (p 0)
  obtain ⟨r,hr,v⟩ := coverInterval h (p 1)
  obtain ⟨k,q,l⟩ := unitChips g h s hs
  obtain ⟨b,w,j⟩ := unitChips g h r hr
  obtain ⟨z,d,n⟩ := rationalAdd k b
  have eq : principal f = principal z := by
    apply add_left_cancel (a := point c.src + point c.src)
    rw [e,← u,← v,← l,← j,n]
    abel
  obtain ⟨a,y⟩ := samePrincipal eq
  exact ⟨s,r,a,hs,hr,fun t ht => by rw [y,d,Pi.add_apply,q t ht,w t ht]⟩

theorem threeSlopes (t s r a : ℝ) : min t s + min t r + a =
    min (s+r+a) (min (min s r+a+t) (a+2*t)) := by
  simp only [min_def]
  split_ifs <;> linarith

theorem doubleSpan (g : IsMetricGraph X) (h : UnitInterval c) (v : ∀ t ∈ c.dom, z (c.run t) = t)
    (m : tropicalize z ∈ H0 (point c.src)) :
    ((Submodule.span T ({tropicalize (fun _ => 0),tropicalize z,
      tropicalize (fun x => 2*z x)} : Set (X → T))) : Set (X → T)) =
      H0 (point c.src + point c.src) := by
  obtain ⟨R,e,_⟩ := sectionModule g (point c.src + point c.src)
  let A : Set (X → T) := {tropicalize (fun _ => 0),tropicalize z,tropicalize (fun x => 2*z x)}
  let U := Submodule.span T A
  have l : U ≤ R := by
    apply Submodule.span_le.mpr
    rw [e]
    obtain ⟨p,q,r⟩ := threeProfiles g m
    rintro _ (rfl|rfl|rfl)
    · exact p
    · exact q
    exact r
  refine subset_antisymm ?_ ?_
  · rw [← e]; exact l
  rintro _ (rfl|⟨f,b,rfl⟩)
  · exact U.zero_mem
  obtain ⟨s,r,a,_,_,val⟩ := doubleForm g h b
  have eq : tropicalize f.val =
      scalar (s+r+a) • tropicalize (fun _ => 0) +
      (scalar (min s r+a) • tropicalize z + scalar a • tropicalize (fun x => 2*z x)) := by
    funext x
    obtain ⟨t,ht,rfl⟩ := coverInterval h x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tropicalize,scalarProd,scalarSum,
      add_zero,val _ ht,v _ ht,threeSlopes]
  rw [eq]
  exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp [A])))
    (U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp [A])))
      (U.smul_mem _ (Submodule.subset_span (by simp [A]))))

end TropicalRR.After036
