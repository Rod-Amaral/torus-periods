import TorusFivePrimeCost

namespace Torus.PrimeBudget
variable {p a z : ℕ}

theorem bill (hp : 0<p) (j n s t u v : ℕ) (size : z/p < t) (incl : t ≤ s)
    (low : p^j*(s-t) ≤ u)
    (child : p^(j+1)*(t+cost p n (z/p)) ≤ v + p^(j+1)*(z/p+1)) :
    p^j*(s+cost p (n+1) z) ≤ u+v+p^j*(z+1) := by
  have amt : z/p+1+(t-(z/p+1))=t := by omega
  have l := Nat.le_mul_of_pos_left (t-(z/p+1)) hp
  have sub := Nat.div_le_self z p
  have bound : s+cost p (n+1) z + p*(z/p+1) ≤
      s-t+p*(t+cost p n (z/p))+(z+1) := by
    rw [cost,mul_add p t]
    have eq : p*(z/p+1)+p*(t-(z/p+1))=p*t := by rw [←mul_add,amt]
    omega
  have b := Nat.mul_le_mul_left (p^j) bound
  rw [mul_add,mul_add (p^j) (s-t+_),mul_add (p^j) (s-t),←mul_assoc (p^j) p,
    ←mul_assoc (p^j) p,←pow_succ] at b
  omega

#print axioms bill
end Torus.PrimeBudget
