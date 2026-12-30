import TropicalRR

open TropicalRR
universe u

example {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X) :
    h1 D = h0 (canonical g - D) := by
  unfold h1 h0
  rw [After036.dualImage g D]

#check eulerCharacteristic
#check After036.mainTheorem
#check After036.serreDuality
#check After036.riemannRoch
#check After026.rankFormulaFromHeights
#check gluingViaDuality
