import TorusFiveArborDoubleWin
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

def axis (f:ι→Point) (hp:p.Prime) (a:ℕ):Axis ι:=
  ⟨p,hp,a,fun i=>(f i).1,fun i=>(f i).2⟩

theorem both_pick (hp:p.Prime) (hq:q.Prime)
    (u:(axis f hp a).Play) (v:(axis f hq b).Play):
    both (axis f hp a) (axis f hq b) V u v=pick (q^b) v.val f (pick (p^a) u.val f V):=by
  ext i
  rw [mem]
  simp only [Axis.hit,axis,pick,mem_filter,and_assoc]

theorem get (hp:p.Prime) (hq:q.Prime) (co:(p^a).Coprime (q^b)) (P:0<k)
    (H:AffineTest (p^a*q^b) k f V):∃W⊆V,AffineTest (p^a*q^b) 1 f W:=by
  have E (u:(axis f hp a).Play) (v:(axis f hq b).Play):
      (both (axis f hp a) (axis f hq b) V u v).card=k:=by
    obtain ⟨w,W,G⟩:=merge (f:=f) (V:=V) co u.2 v.2
    rw [both_pick,←G,H.every (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)) W]
  have F:Good (axis f hp a) (axis f hq b) V:=
    ⟨fun u v=>card_pos.mp (by rw [E];exact P),Or.inl (fun u w v=>by rw [E,E])⟩
  obtain ⟨W,Y,T⟩:=F.win
  refine ⟨W,Y,fun t c=>?_⟩
  let g:=fun y:ℤ=>t*y+c
  have L (l):Local l g:=fun _ _ _ _ h=>(h.mul_left t).add_right c
  rw [pick_mul (u:=g) (v:=g) co (fun _=>.refl _) (fun _=>.refl _)]
  have C:=T ⟨g,L _⟩ ⟨g,L _⟩
  rw [both_pick] at C
  exact C

#print axioms get

end Torus.Projection.Box.TwoAxes
