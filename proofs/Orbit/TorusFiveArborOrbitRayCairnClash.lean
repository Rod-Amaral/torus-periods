import TorusFiveArborOrbitRayCairn
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare
open Halo (block in_block)
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def snag (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i:Fin t) (w:ZMod q) (d e:ℕ) (k:Fin t):Prop:=
  k∉live F y P ∧ Gale.inside F y i w d k ∧
  F.h (k,y,0) ≡ P.val [ZMOD (q^e:ℕ)] ∧ ¬F.h (k,x,w) ≡ P.val [ZMOD (q^e:ℕ)]

theorem clash (C:Rise F x y P i j d w)
    (I:snag F x y P i w d e k) (J:snag F x y P i w d h l) (H:e≤h):k=l:=by
  obtain ⟨K,U,A,B⟩:=I
  obtain ⟨_,V,G,_⟩:=J
  unfold Gale.inside at U V
  have E:k≠i:=fun z=>K (z.symm ▸ C.toSingle.mem)
  have D:k≠j:=fun z=>K (z.symm ▸ C.mem)
  have Y:¬F.h (k,x,w) ≡ F.h (k,y,0) [ZMOD (2^d:ℕ)]:=
    fun L=>C.outside E D (L.trans U)
  have Q:¬F.h (k,x,w) ≡ F.h (k,y,0) [ZMOD (q^e:ℕ)]:=
    fun L=>B (L.trans A)
  have xy:=C.xy
  by_contra Z
  exact (F.ok (k,y,0) (l,y,0) (k,x,w) (by simp [Z]) (by simp [xy.symm])
    (by simp [xy.symm]) (chase (V.trans U.symm) Y)
    (chase ((baseEq H G).trans A.symm) Q)).2.1 rfl

theorem snagged (C:Rise F x y P i j d w)
    (I:u∈sound F x y i j) (K:k∉live F y P) (E:F.S (k,y,0)=F.S (j,y,u)):
    ∃e,snag F x y P i w d e k:=by
  obtain ⟨e,_,A,B⟩:=flight C.toSingle C.mem K E w
  have U:F.h (k,y,0) ≡ F.h (j,y,u) [ZMOD (2^a:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp E
  exact ⟨e,K,(baseEq C.lt.le U).trans (C.near (.inr rfl) (.inl rfl) I C.active),A,B⟩

end
end Torus.Duplex.Ridge.Cairn
