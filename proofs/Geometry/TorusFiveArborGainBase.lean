import TorusFiveArborShapes
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

structure Narrow (b:ℕ) (z:ℕ→ℤ) : Prop where
  good:Feasible 3 3 (b+4) z
  live:¬Quiet 3 3 z
  bound:∀x<3^3,waste 3 3 b z x≤15

structure Slim (b:ℕ) (z:ℕ→ℤ) : Prop where
  good:Feasible 3 2 (b+3) z
  live:¬Quiet 3 2 z
  bound:∀x<3^2,waste 3 2 b z x≤5

theorem Narrow.false6 (H:Narrow b z) (P:Shortfall 3 2 b 6 z):False:=by
  obtain ⟨x,hx,L⟩:=P
  have:=H.bound x hx
  norm_num at L
  omega

theorem Narrow.slice4 (H:Narrow b z) (i:T):Shortfall 3 1 b 4 (child z i):=by
  have V:Feasible 3 (0+2) (0+2+(b+1)) (child z i):=by
    rw [show 0+2+(b+1)=b+3 by omega];exact H.good.restrict i
  exact V.short2 (by decide)

theorem Narrow.flat (H:Narrow b z):¬Active (root 3 z):=by
  intro V
  obtain ⟨i,l,li,e⟩:=H.good.duplicate (by decide)
  exact H.false6 ((Shortfall.active H.good V li e (H.slice4 i)).weak (by decide))

theorem Narrow.row (H:Narrow b z) (i:T):Slim b (child z i):=by
  refine ⟨H.good.restrict i,fun Q=>?_,?_⟩
  · exact H.false6 ((Shortfall.exit H.good H.live H.flat Q (H.slice4 i)).weak (by decide))
  intro x hx
  have:=H.bound _ (put_lt i hx)
  have J:=waste_branch H.good.lip i 2 b x
  norm_num at J
  omega

theorem Slim.false6 (H:Slim b z) (P:Shortfall 3 1 b 6 z):False:=by
  obtain ⟨x,hx,L⟩:=P
  have:=H.bound x hx
  norm_num at L
  omega

theorem Slim.slice3 (H:Slim b z) (i:T):Shortfall 3 0 b 3 (child z i):=by
  have F:Feasible 3 (0+1) (0+1+(b+1)) (child z i):=by
    rw [show 0+1+(b+1)=b+2 by omega];exact H.good.restrict i
  exact F.short1 (by decide)

theorem Slim.flat (H:Slim b z):¬Active (root 3 z):=by
  intro V
  obtain ⟨i,l,li,e⟩:=H.good.duplicate (by decide)
  exact H.false6 (Shortfall.active H.good V li e (H.slice3 i))

theorem Slim.vary (H:Slim b z) (i:T):Active (root 3 (child z i)):=by
  by_contra v
  have Q:=all_quiet (Lip.sub H.good.lip i) v (fun _=>zero_quiet 3 _)
  exact H.false6 (Shortfall.exit H.good H.live H.flat Q (H.slice3 i))

theorem Slim.deep (H:Slim b z):2≤b:=by
  have E:=H.good.index_le (by decide)
  rw [two_cost] at E
  omega

#print axioms Narrow.row
#print axioms Slim.vary

end Torus.Pencil.Trio.Gain
