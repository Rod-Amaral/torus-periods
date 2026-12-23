import TorusFiveCoreOrder
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}


variable {k:ℕ}


theorem repeat_divides (hm:0<m) (hn:0<n) (h:tau m n=2*m) (eq:2*n=m^2*k)
    (hp:p.Prime) (odd:2<p) (multi:1<m.factorization p) : p∣k := by
  have g:=repeat_cost hm hn h hp odd multi
  have hk:0<k:= Nat.pos_of_mul_pos_left (show 0<m^2*k by rw [←eq];positivity)
  have f:=congrArg (fun t:ℕ=>t.factorization p) eq
  by_contra nod
  simp only [Nat.factorization_mul (by decide:2≠0) hn.ne',Nat.factorization_mul
    (pow_ne_zero 2 hm.ne') hk.ne',Nat.factorization_pow,add_apply,smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd nod] at f
  omega

theorem Ordered.test (ord:Ordered l) (hm:1<m) (hn:0<n) (h:tau m n=2*m)
    (eq:2*n=m^2*k) (all:∀p∈l,p∣m ∧ ¬p∣k) : Spaced 1 l := by
  have d:=ord.dvd (fun p u=>(all p u).1)
  obtain ⟨r,rfl⟩:=d
  have h0:0<l.prod*r:=by omega
  have hr:=Nat.pos_of_mul_pos_left h0
  have c:l.prod.Coprime (r^2*k) := by
    apply Nat.coprime_of_dvd
    intro p hp dp g
    have mem:=ord.factor hp dp
    have nd:=(all p mem).2
    have dr:=hp.dvd_of_dvd_pow ((hp.dvd_mul.mp g).resolve_right nd)
    have m:1<(l.prod*r).factorization p:=by
      rw [Nat.factorization_mul ord.pos.ne' hr.ne',add_apply]
      have := hp.factorization_pos_of_dvd ord.pos.ne' dp
      have := hp.factorization_pos_of_dvd hr.ne' dr
      omega
    exact nd (repeat_divides h0 hn h eq hp (by have:=ord.each mem;omega) m)
  have e:=mono_height hm hn (dvd_mul_left n 2)
  rw [h] at e
  have s := full_dvd_width ord.pos (by positivity:0<2*n) hr
    (le_antisymm (tau_bound _ _) e)
  rw [eq,mul_pow,mul_assoc] at s
  have hk:0<k:= Nat.pos_of_mul_pos_left (show 0<(l.prod*r)^2*k by rw [←eq];positivity)
  have lp:=ord.pos
  rw [strip _ _ _ lp (Nat.pow_pos lp) (by positivity) (c.mul_left (c.pow_left 2))] at s
  exact (square_test ord).mp s

theorem selected (hm:1<m) (hn:0<n) (h:tau m n=2*m)
    (eq:2*n=m^2*k) (hc:∀p∈s,p∈m.primeFactors ∧ 43≤p ∧ ¬p∣k) :
    ∃ l:List ℕ, Ordered l ∧ Spaced 1 l ∧ (∀p,p∈l ↔ p∈s) ∧ l.prod=∏p∈s,p := by
  obtain ⟨l,o,e,t⟩:=order_set (s:=s)
    (fun p j=>⟨(Nat.mem_primeFactors.mp (hc p j).1).1,(hc p j).2.1⟩)
  refine ⟨l,o,o.test hm hn h eq ?_,e,t⟩
  intro p h
  have v:=hc p ((e p).mp h)
  exact ⟨(Nat.mem_primeFactors.mp v.1).2.1,v.2.2⟩

#print axioms repeat_divides
#print axioms selected
end Torus.Stack
