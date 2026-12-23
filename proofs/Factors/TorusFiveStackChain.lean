import TorusFiveStackPower
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


def Ordered : List ℕ → Prop
  | [] => True
  | p::l => p.Prime ∧ 43≤p ∧ (∀ q∈l, q<p) ∧ Ordered l

def Spaced (a:ℕ) : List ℕ → Prop
  | [] => True
  | p::l => Spaced a l ∧ 2*(a*l.prod)≤p

structure Basis (a b : ℕ) : Prop where
  width : 0<a
  height : 0<b
  peak : tau a b=2*a
  ready : ∀ p:ℕ, p.Prime → 43≤p → (a*b).Coprime p ∧ Rigid a b p

variable {l:List ℕ}
theorem Ordered.pos (ord:Ordered l) : 0<l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [Ordered] at ord
    exact Nat.mul_pos ord.1.pos (ih ord.2.2.2)

theorem Ordered.coprime (ord:Ordered l) (hp:p.Prime) (lt:∀ q∈l,q<p) :
    l.prod.Coprime p := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [Ordered] at ord
    exact ((Nat.coprime_primes ord.1 hp).mpr (lt q List.mem_cons_self).ne).mul_left
      (ih ord.2.2.2 (fun r u=>lt r (List.mem_cons_of_mem q u)))

theorem width_cons (a p:ℕ) (l:List ℕ) :
    a*(p::l).prod=a*l.prod*p := by rw [List.prod_cons];ring

theorem height_cons (b p:ℕ) (l:List ℕ) :
    b*(p::l).prod^2=b*l.prod^2*p^2 := by rw [List.prod_cons];ring

theorem Basis.join (B:Basis a b) (ord:Ordered l) (hp:p.Prime) (big:43≤p)
    (lt:∀ q∈l, q<p) :
    (a*l.prod*(b*l.prod^2)).Coprime p ∧ Rigid (a*l.prod) (b*l.prod^2) p := by
  induction l with
  | nil => simpa using B.ready p hp big
  | cons q l ih =>
    rw [Ordered] at ord
    rw [width_cons,height_cons]
    have qp:=lt q List.mem_cons_self
    obtain ⟨ap,S⟩:=ih ord.2.2.2 (fun r u=>lt r (List.mem_cons_of_mem q u))
    have cq:=(Nat.coprime_primes ord.1 hp).mpr qp.ne
    have cq' := cq.mul_left (cq.pow_left 2)
    have ca : (a*l.prod*(b*l.prod^2)).Coprime q := by
      have u:= (B.ready q ord.1 ord.2.1).1
      have v := ord.2.2.2.coprime ord.1 ord.2.2.1
      rw [mul_mul_mul_comm]
      exact u.mul_left (v.mul_left (v.pow_left 2))
    let _ : Fact p.Prime:=⟨hp⟩
    let _ : Fact q.Prime:=⟨ord.1⟩
    constructor
    · rw [mul_mul_mul_comm]
      exact ap.mul_left cq'
    exact S.mul (rigid_prime ord.2.1 qp) (Nat.mul_pos B.width ord.2.2.2.pos) ord.1.pos hp.pos
      (ca.mul_right (ca.pow_right 2)) (ap.mul_right (ap.pow_right 2))
      (cq'.mul_right (cq'.pow_right 2))

#print axioms Basis.join
end Torus.Stack
