import TorusFiveArborMosaicFence
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Link.interval (Z:F.Link i j x y h P) (odd:2<q) (lt:d<a)
    (H:F.Sync {i,j} d) (gap:F.Apart d i x y u)
    (crossing:∀k,F.Here k y h P → F.Here k x h P)
    (S:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]):
    F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]:=by
  by_cases E:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]
  · by_contra out
    apply Z.noEscape odd lt gap E out
    intro w B
    have V:=(gap.both Z.xy Z.ne H).opp.fence Z.xy.symm Z.b₁ Z.b₀
      (B.trans (gap.opp.crossed Z.xy.symm Z.ne H).symm)
    exact out (crossing l (Z.b₁.transfer V odd) v)
  have J:=halves (H (i,y,u) (by simp) (i,x,u) (by simp)) S gap E
  exact (gap.both Z.xy Z.ne H).fence Z.xy Z.b₀ Z.b₁ (J.trans (gap.crossed Z.xy Z.ne H).symm)

theorem Board.Link.two (Z:F.Link i j x y h P) (odd:2<q):
    ∃v w,F.S (j,y,v)≠F.S (j,y,w):=by
  obtain ⟨v,w,N⟩:=Z.varies
  refine ⟨v,w,?_⟩
  intro E
  let c:=(w-v)/(dig q (q^h) (F.h (j,y,w))-dig q (q^h) (F.h (j,y,v)))
  let z:=v+(dig q (q^h) (F.h (j,x,0))-dig q (q^h) (F.h (j,y,v)))*c
  have K:∀u,dig q (q^h) (F.h (j,x,u))=dig q (q^h) (F.h (j,x,0)):=by
    intro r
    by_contra G
    exact (by
      have A:=(F.sheet univ x).split odd (mem_univ _) (mem_univ _) Z.ne
      have R:=Z.still
      unfold Board.Moves at R
      push Not at R
      exact G (A.calm Z.a₀ Z.b₀ R _ _))
  have L:=Fair.ray (n:=q^(b+1)) (s:=v) (r:=w) (z:=z) (c:=c)
    ((Z.b₁ w).trans (Z.b₁ v).symm) ((Z.b₀ z).trans (Z.b₁ v).symm)
    (by unfold c;field_simp [sub_ne_zero.mpr N.symm]) (by rw [K z];exact add_sub_cancel_left _ _)
  have vw:v≠w:=by rintro rfl;exact N rfl
  exact (F.ok (j,y,v) (j,y,w) (j,x,z) (by simp [vw]) (by simp [Z.xy.symm])
    (by simp [Z.xy.symm]) (Fair.twin E) L).1 rfl

end
end Torus.Duplex.Ridge
