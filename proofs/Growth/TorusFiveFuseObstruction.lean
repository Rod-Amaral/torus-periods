import TorusFiveFusePromote
import TorusFiveFuseRotate
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

theorem axis : ∀a b c u:K,a≠b→a≠c→b≠c→u≠0→
    ∃r:K,r≠0 ∧ (-r)*(b-a)=u ∧ (-r)*(c-a)= -u ∧ r*(c-a)=u:=by decide +kernel

theorem lock_condition {c:K} (ab:a≠b) (ac:a≠c) (bc:b≠c) (B:Double z b p u)
    (large:9≤countAt z c p 0) (negative:0<countAt z c p (-u))
    (endpt:9<countAt z c p 0 ∨ 0<countAt z c p u):
    ∃r:K,r≠0 ∧ 9<bill z a p (-r) ∧ 27≤bill z a p 0 ∧
        (bill z a p r=0→27<bill z a p 0):=by
  obtain ⟨r,nr,V,W,F⟩:=axis a b c u ab ac bc B.ne
  refine ⟨r,nr,?_,?_,?_⟩
  · rw [breakdown ab ac bc,V,W,B.singles];omega
  · rw [breakdown ab ac bc,zero_mul,zero_mul,B.two];omega
  · rw [breakdown ab ac bc,breakdown ab ac bc,F,zero_mul,zero_mul,B.two]
    omega

theorem obstruction {c:K} (cap:FitsSlots 3 4 4 z)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (A:Double z a p u) (B:Double z b p v)
    (large:9≤countAt z c p 0) (negative:0<countAt z c p (-u))
    (endpt:9<countAt z c p 0 ∨ 0<countAt z c p u)
    (negv:0<countAt z c p (-v))
    (endv:9<countAt z c p 0 ∨ 0<countAt z c p v):False:=by
  obtain ⟨G⟩:=toGroup A cap
  obtain ⟨H⟩:=toGroup B cap
  obtain ⟨r,nr,hot,lots,extra⟩:=lock_condition ab ac bc B large negv endv
  obtain ⟨t,nt,ht,lt',et⟩:=lock_condition ab.symm bc ac A large negative endpt
  obtain ⟨m,n,E⟩:=forced (H.ledger cap) nt ht lt' et
  obtain ⟨s,S⟩:=H.third4 E
  obtain ⟨i,j,h⟩:=G.every cap nr hot lots extra (H.e m n+s*(a-b))
  have N:G.point i j false≠H.point m n true:=by
    intro w
    have V:=congrArg (fun x:ℕ=>(x:K)) w
    rw [G.hit,H.hit] at V
    contradiction
  have P:=G.peer H ab h
  have Q:=exclude cap (H.small m n false) (H.small m n true) S le_rfl (Or.inr rfl)
    (G.small i j false) N
  omega


#print axioms obstruction
end Torus.Pencil.Fuse
