import TorusFloor

/-! Minimal cost of descending a tree with at most p children per vertex.
The variable n counts the other leaves besides the selected one. -/
namespace Torus.PrimeBudget
variable {p n m : ℕ}

def cost (p : ℕ) : ℕ → ℕ → ℕ
  | 0,n => n
  | a+1,n => n-n/p+p*cost p a (n/p)

theorem monotone (hp : 0<p) (a : ℕ) (le : n≤m) :
    cost p a n + (m-n) ≤ cost p a m := by
  induction a generalizing n m with
  | zero => simp only [cost];omega
  | succ a ih =>
    have h := ih (n:=n/p) (m:=m/p) (Nat.div_le_div_right le)
    have h' := Nat.mul_le_mul_left p h
    rw [mul_add] at h'
    have h1 := Nat.le_mul_of_pos_left (m/p-n/p) hp
    have h2 := Nat.div_le_self n p
    have h3 := Nat.div_le_self m p
    rw [cost,cost]
    omega

theorem step (hp : 0<p) (a : ℕ) (pos : 0<n) (hi : n≤p*m) (le : m≤n) :
    cost p (a+1) (n-1) ≤ n-m+p*cost p a (m-1) := by
  have sm : (n-1)/p<m := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm];omega)
  have h := monotone (n:=(n-1)/p) (m:=m-1) hp a (by omega)
  have h' := Nat.mul_le_mul_left p h
  rw [mul_add] at h'
  have h1 := Nat.le_mul_of_pos_left (m-1-(n-1)/p) hp
  have h2 := Nat.div_le_self (n-1) p
  rw [cost]
  omega

theorem linear (hp : 0<p) (a n : ℕ) :
    (a*(p-1)+1)*(n+1) ≤ p*cost p a n + p^a := by
  induction a generalizing n with
  | zero =>
    simp only [cost,zero_mul,zero_add,one_mul,pow_zero]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hp) _
  | succ a ih =>
    have hi := Nat.mul_le_mul_left p (ih (n/p))
    have hj := Nat.mul_le_mul_left (a*(p-1)) (Nat.lt_mul_div_succ n hp)
    have eq : (a+1)*(p-1)+1=a*(p-1)+p := by rw [add_mul,one_mul];omega
    have ed := Nat.div_le_self n p
    rw [eq,cost,pow_succ']
    calc
      _ = a*(p-1)*(n+1) + p*((n-n/p)+(n/p+1)) := by
        rw [←add_assoc, Nat.sub_add_cancel ed,add_mul]
      _ ≤ a*(p-1)*(p*(n/p+1))+p*((n-n/p)+(n/p+1)) := by
        exact Nat.add_le_add_right hj _
      _ = p*(n-n/p)+p*((a*(p-1)+1)*(n/p+1)) := by ring
      _ ≤ p*(n-n/p)+p*(p*cost p a (n/p)+p^a) := Nat.add_le_add_left hi _
      _ = _ := by ring

#print axioms step
#print axioms linear
end Torus.PrimeBudget
