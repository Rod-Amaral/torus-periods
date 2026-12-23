import TorusFiveArborMosaicInterval
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Link.depth (Z:F.Link i j x y h P) (odd:2<q) (lt:d<a)
    (H:F.Sync {i,j} d) (gap:F.Apart d i x y u):d+2≤a:=by
  by_contra! L
  have E:a=d+1:=by omega
  subst a
  have Q (v:ZMod q):F.S (j,y,v)=F.S (j,y,u):=by
    have N:¬F.h (j,y,v) ≡ F.h (i,y,u) [ZMOD (2^(d+1):ℕ)]:=by
      intro A
      have equal:F.S (j,y,v)=F.S (i,y,u):=(ZMod.intCast_eq_intCast_iff _ _ _).mpr (A)
      have V:=F.ok (j,y,v) (i,y,u) (j,x,v) (by simp [Z.ne.symm]) (by simp [Z.xy.symm])
        (by simp [Z.xy.symm]) (Fair.twin equal) (right_switch (chase
        ((Z.b₀ v).trans (Z.b₁ v).symm) (fun e=>Z.a₁ u (e.trans (Z.b₁ v)))))
      exact V.2.1 rfl
    have K:=halves (H (i,x,u) (by simp) (i,y,u) (by simp))
      (H (j,y,v) (by simp) (i,y,u) (by simp)) gap.opp N
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by
      exact K.trans (gap.opp.crossed Z.xy.symm Z.ne H).symm)
  obtain ⟨v,w,N⟩:=Z.two odd
  exact N ((Q v).trans (Q w).symm)

end
end Torus.Duplex.Ridge
