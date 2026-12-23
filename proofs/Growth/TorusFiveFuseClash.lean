import TorusFiveFuseHole
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

namespace Group
variable (G:Group z a p)

variable (H:Group z b p)

theorem peer (ab:a≠b) (eq:G.e i j=H.e k l+r*(a-b)) :
    1≤power z (H.point k l false) (G.point i j false) 4 r:=by
  refine earns (h:=0)
    (X:=(G.point i j false:ℤ)-H.point k l false)
    (Y:=((G.e i j).val:ℤ)-(H.e k l).val+3*(G.f i j).val-3*(H.f k l).val+
      9*G.tail i j false-9*H.tail k l false)
    (by decide) (by simp) ?_ ?_ ?_
  · simpa [G.hit,H.hit] using sub_ne_zero.mpr ab
  · rw [G.read,H.read];ring
  · simpa [G.hit,H.hit,show (3:K)=0 by decide,show (9:K)=0 by decide] using sub_eq_iff_eq_add'.mpr eq

include G H in
theorem clash (cap:FitsSlots 3 4 4 z) (ab:a≠b) (nz:r≠0) (hot:9<bill z a p (-r))
    (lots:27≤bill z a p 0) (extra:bill z a p r=0→27<bill z a p 0)
    (warm:∀t,t≠0→0<bill z b p t) : False:=by
  have E:H.slope 0 0=0:=
    locked (H.ledger cap) 0 0 (fun t h=>(warm t h).trans_le (Nat.le_add_right _ _))
  obtain ⟨s,S⟩:=H.third4 E
  obtain ⟨i,j,h⟩:=G.every cap nz hot lots extra (H.e 0 0+s*(a-b))
  have N:G.point i j false≠H.point 0 0 true:=by
    intro w
    have V:=congrArg (fun x:ℕ=>(x:K)) w
    rw [G.hit,H.hit] at V
    contradiction
  have P:=G.peer H ab h
  have Q:=exclude cap (H.small 0 0 false) (H.small 0 0 true) S le_rfl (Or.inr rfl)
    (G.small i j false) N
  omega

#print axioms clash
end Group

end Torus.Pencil.Fuse
