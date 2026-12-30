module
public import TropicalRR.Next.Replace

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N) (D : Divisor X)

def leftIncrease (t : N.Height) (e : M.Edge) :=
  max (adjustedCeil C D t e 0 - ⌈meanSlope C D t e⌉) 0

def rightIncrease (t : N.Height) (e : M.Edge) :=
  max (⌈meanSlope C D t e⌉ - adjustedCeil C D t e (Fin.last _)) 0

def endIncrease (t : N.Height) (v : M.Vertex) (e : M.Edge) :=
  (if M.start e = v then leftIncrease C D t e else 0) +
  (if M.finish e = v then rightIncrease C D t e else 0)

theorem increaseNonneg (t : N.Height) (v : M.Vertex) (e : M.Edge) :
    0 ≤ endIncrease C D t v e := by
  unfold endIncrease leftIncrease rightIncrease
  split_ifs <;> omega

variable {t u : N.Height}

theorem termChange (h : Replaced C D t u) (v : M.Vertex) (e : M.Edge) :
    outerTerms C t v.val e - outerTerms C u v.val e ≤ endIncrease C D t v e := by
  have k (j) : chainCeil C u e j = ⌈meanSlope C D t e⌉ + offset C D e j := by
    have q := subtractOffset C D u e j
    rw [adjustedCeil,h.2 e j] at q
    omega
  simp only [outerTerms,endsAt,atPoint,endIncrease,leftIncrease,rightIncrease,subtractOffset,
    k,Subtype.ext_iff,Model.start,Model.finish]
  split_ifs <;> omega

theorem oldChange (a : Generic N t) (g : Generic N u) (h : Replaced C D t u) (v : M.Vertex) :
    positivePart (b N D u) v.val ≤
      positivePart (b N D t) v.val + ∑ e, endIncrease C D t v e := by
  have l := Finset.sum_le_sum (s := Finset.univ) fun e _ => termChange C D h v e
  rw [Finset.sum_sub_distrib] at l
  have p : 0 ≤ ∑ e, endIncrease C D t v e :=
    Finset.sum_nonneg fun e _ => increaseNonneg C D t v e
  rw [pp,pp,defectOld C D g,defectOld C D a]
  omega

theorem edgePayment (a : Generic N t) (e : M.Edge) :
    (∑ v, endIncrease C D t v e) ≤
      ∑ i, positivePart (b N D t) (cutNode C e i).val := by
  simp only [endIncrease,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    pp,internalDrop C D a]
  obtain ⟨i,j⟩ := boundMean C D t e
  exact positiveVariation _ (adjustedCeil C D t e) _ i j

theorem degreeChange (a : Generic N t) (g : Generic N u) (h : Replaced C D t u) :
    degree (positivePart (b N D u)) ≤ degree (positivePart (b N D t)) := by
  have s : Supports N (b N D t) := liftSupport _
  rw [vertexSum (supportPos (replacementSupport C D g h)),vertexSum (supportPos s),sumNodes C]
  have l := Finset.sum_le_sum (s := Finset.univ) fun v _ => oldChange C D a g h v
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun v e => endIncrease C D t v e)] at l
  exact l.trans (add_le_add le_rfl (Finset.sum_le_sum fun e _ => edgePayment C D a e))

theorem moveDefectToVertices :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X) (h : Refines N M)
    (D : Divisor X), Supports N D → ∀ t : N.Height, Generic N t →
    ∃ u : N.Height, Generic N u ∧ Supports M (b N D u) ∧
      degree (positivePart (b N D u)) ≤ degree (positivePart (b N D t)) ∧
      (Supports M D → Generic M (restrictHeight h u) ∧ b M D (restrictHeight h u) = b N D u) := by
  intro X _ M N h D _ t a
  obtain ⟨C,_⟩ := cutDataOfSubset M N h
  obtain ⟨y,k,b,_,r⟩ := moveEndpoints C D a
  obtain ⟨u,w⟩ := replaceSlopes C D y
  have g := replacementGeneric C D r w
  refine ⟨u,g,replacementSupport C D g w,?_,fun d => replacementCoarse C D w d r⟩
  rw [← b]
  exact degreeChange C D k g w

end TropicalRR.Next
