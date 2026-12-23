import TorusFiveArborMosaicPeriod
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


structure Board.Contact (F:Board q a b t) (i j:Fin t) (x y:ZMod 2) (h:ℕ) (P:ℤ):Prop where
  xy : x≠y
  X : F.Here i x h P
  Y : F.Here j y h P
  A : F.Away i y h P
  B : F.Away j x h P
  same : ∃u,F.E (i,x,u)=F.E (j,y,u)

omit [Fact q.Prime] in
theorem Board.Contact.ne (C:F.Contact i j x y h P):i≠j:=fun e=>C.A 0 (e.symm ▸ C.Y _)

omit [Fact q.Prime] in
theorem Board.Contact.flip (C:F.Contact i j x y h P):F.Contact j i y x h P:=
  ⟨C.xy.symm,C.Y,C.X,C.B,C.A,let ⟨u,U⟩:=C.same;⟨u,U.symm⟩⟩

theorem Board.Sync.against (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (X:F.Here i x h P) (Y:F.Here j y h P) (A:F.Away i y h P)
    (e:F.bit d i u≠F.bit d j u) : ∀w,F.bit d i u=F.bit d i w:=by
  let s:=x-F.bit d i u
  have U:s+F.bit d i u=x:=sub_add_cancel _ _
  have V:s+F.bit d j u=y:=by
    have V:s=y-F.bit d j u:=by
      by_contra G;exact e ((switch x y _ _ xy).mp G)
    rw [V,sub_add_cancel]
  have R:∀w,s+F.bit d i w=x:=(H.sheet big lt s).fixed odd hi hj ne xy X A Y U V
  exact fun w=>add_left_cancel (U.trans (R w).symm)

theorem Board.Contact.locked (C:F.Contact i j x y h P) (odd:2<q)
    (H:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (hi:i∈T) (hj:j∈T) (v:ZMod q):F.bit d i v=F.bit d j v:=by
  by_contra N
  obtain ⟨u,U⟩:=C.same
  have A:=H.against big lt odd hi hj C.ne C.xy C.X C.Y C.A N u
  have B:=H.against big lt odd hj hi C.ne.symm C.xy.symm C.Y C.X C.B (Ne.symm N) u
  exact N (A.trans ((H.align odd big lt C.xy hi hj U).trans B.symm))

end
end Torus.Duplex.Ridge
