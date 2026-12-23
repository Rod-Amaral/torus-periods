import TorusFiveArborMosaicFour
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Link.eight (Z:F.Link i j x y b P.val)
    (crossing:∀l,F.Here l y b P.val → F.Here l x b P.val)
    (K:F.Inside k x P) (L:F.Inside k y P) (ik:i≠k) (jk:j≠k):
    8≤(F.plots y P).card+(F.plots x P).card:=by
  obtain ⟨d,u,lt,H,gap⟩:=Z.swap (by decide)
  have size:=Z.depth (by decide) lt H gap
  have E (l v) (G:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]):F.rootAt x l v=P:=by
    have B:=Z.interval (by decide) lt H gap crossing G
    simpa [Board.rootAt] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr B
  have C:F.S (k,x,u)∈F.plots x P:=
    F.plotsBill x P (mem_union_left _ (Board.paired_pool Z.xy K L u))
  have higher:=F.plotFour size E C (gap.exclude Z.xy Z.ne H ik jk)
  have J:=(Board.inside_iff (P:=P)).mpr Z.b₀
  have R:=(Board.inside_iff (P:=P)).mpr Z.b₁
  have B (v):F.S (j,y,v)∈F.pool y P:=Board.paired_pool Z.xy.symm R J v
  have O (v):F.S (k,y,u)≠F.S (j,y,v):=by
    intro W
    exact gap.opp.exclude Z.xy.symm Z.ne H ik jk
      ((baseEq lt.le ((ZMod.intCast_eq_intCast_iff _ _ _).mp W)).trans
        (H (j,y,v) (by simp) (i,y,u) (by simp)))
  obtain ⟨v,w,W⟩:=Z.two (by decide)
  have three:3≤(F.pool y P).card:=by
    have T:({F.S (k,y,u),F.S (j,y,v),F.S (j,y,w)}:Finset (ZMod (2^a)))⊆F.pool y P:=
      insert_subset (Board.paired_pool Z.xy.symm L K u) (insert_subset (B v) (singleton_subset_iff.mpr (B w)))
    have V:=card_le_card T
    simpa [O,W] using V
  have:=F.plotPool y P
  omega

end
end Torus.Duplex.Ridge
