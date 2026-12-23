import TorusFiveCoreSelect
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}


variable {k:ℕ}


theorem price_bound (hm:1<m) (hn:0<n) (h:tau m n=2*m) (eq:2*n=m^2*k)
    (hp:2≤P) (hc:∀p∈s,p∈m.primeFactors ∧ 43≤p ∧ p≤P) :
    2*(∏p∈s,p) ≤ P^2*k := by
  let A:=s.filter (fun p=>p∣k)
  let B:=s.filter (fun p=>¬p∣k)
  obtain ⟨l,o,e,t⟩:=order_set (s:=A) (fun p h=>
    ⟨(Nat.mem_primeFactors.mp (hc p (mem_filter.mp h).1).1).1,(hc p (mem_filter.mp h).1).2.1⟩)
  have hk:0<k:=Nat.pos_of_mul_pos_left (show 0<m^2*k by rw [←eq];positivity)
  have cost : (∏p∈A,p) ≤ k := by
    rw [←t]
    exact Nat.le_of_dvd hk (o.dvd (fun p u=>(mem_filter.mp ((e p).mp u)).2))
  obtain ⟨w,r,g,f,u⟩:=selected (s:=B) hm hn h eq (fun p j=>
    ⟨(hc p (mem_filter.mp j).1).1,(hc p (mem_filter.mp j).1).2.1,(mem_filter.mp j).2⟩)
  have left : 2*(∏p∈B,p)≤P^2 := by
    rw [←u]
    exact r.bounded g hp (fun p a=>(hc p (mem_filter.mp ((f p).mp a)).1).2.2)
  have all : (∏p∈A,p)*(∏p∈B,p)=∏p∈s,p := prod_filter_mul_prod_filter_not s (fun p=>p∣k) _
  rw [←all,mul_comm (∏p∈A,p),←mul_assoc]
  exact Nat.mul_le_mul left cost

theorem general_lower (hm:1<m) (hn:0<n) (h:tau m n=2*m) (hp:2≤P)
    (hc:∀p∈s,p∈m.primeFactors ∧ 43≤p ∧ p≤P) :
    m^2*(∏p∈s,p)≤P^2*n := by
  obtain ⟨k,eq⟩:=required (by omega) hn h
  have g:=price_bound hm hn h eq hp hc
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<2)
  calc
    _ = m^2*(2*(∏p∈s,p)) := by ring
    _ ≤ m^2*(P^2*k) := Nat.mul_le_mul_left _ g
    _ = P^2*(m^2*k) := by ring
    _ = _ := by rw [←eq];ring

def primesTo (m P:ℕ) := m.primeFactors.filter (fun p=>43≤p ∧ p≤P)

theorem first_lower (hm:1<m) (hp:2≤P) :
    m^2*(∏p∈primesTo m P,p)≤P^2*firstFull m := by
  have f:=first_least hm
  exact general_lower hm f.1.1 ((tau_bound _ _).antisymm ((tau_isGreatest hm f.1.1).2
    f.1.2)) hp (fun _ u=>mem_filter.mp u)

#print axioms general_lower
#print axioms first_lower
end Torus.Stack
