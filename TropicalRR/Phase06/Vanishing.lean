module
public import TropicalRR.Next.Alternative
public import TropicalRR.Next.Complement

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D E : Divisor X}

theorem supportSum (u : Supports M D) (v : Supports M E) : Supports M (D+E) :=
  supportIff.mpr fun x h => by
    rw [Finsupp.add_apply,supportIff.mp u _ h,supportIff.mp v _ h,zero_add]

theorem zeroDefect (g : IsMetricGraph X) (d : Supports M D) (h : EmptySystem D)
    (e : degree D = genus g - 1) : ∃ t, Generic M t ∧ b M D t = 0 := by
  obtain ⟨t,p,q⟩ := (empty_iff_exists_generic_nonpositive M D d).mp h
  have w := (Next.complement g M D d t p).1
  have a : Effective (0 - b M D t) := sub_nonneg.mpr q
  have z : degree (0 : Divisor X) = 0 := map_zero Finsupp.degree
  have k := zeroDegree a (by rw [degreeSub,z]; omega)
  exact ⟨t,p,(sub_eq_zero.mp k).symm⟩

end TropicalRR.After036
