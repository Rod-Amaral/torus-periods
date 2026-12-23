import TorusFiveArborOrbitRayHaloMany
namespace Torus.Duplex.Ridge.Flare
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


def loss (h n s:ℕ):ℕ:=2*h+(s+2)*n

structure Gains (q h n s:ℕ) [Fact q.Prime]:Prop where
  big:17≤q
  basic:2≤h
  room:3*q≤2^s
  thin:Incidence q h n

structure Cheap (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i:Fin t) (h n s:ℕ):Prop extends Single F x y P i where
  gain:Gains q h n s
  cheap:(stash F x (live F x P)).card<3*q

theorem Cheap.paired (Z:Cheap F x y P i h n s) (u:ZMod q):
    F.h (i,x,u) ≡ F.h (i,y,u) [ZMOD (2^(a-s):ℕ)]:=by
  by_contra N
  obtain ⟨d,D,_,A⟩:=Fair.firstDiff N
  have B:¬F.h (i,y,u) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]:=
    fun E=>A (digitEq (by decide:0<2) (Nat.lt_succ_self d) E.symm)
  have V (j:Fin t) (v:ZMod q)
      (E:F.h (j,x,v) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]):j∈live F x P:=by
    by_contra K
    have H:¬F.h (j,x,v) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)]:=by
      intro G
      exact K (present.mpr ((Z.here.transfer (G.trans (Z.here u)) (by have :=Z.big;omega)) 0))
    have XY:=Z.xy
    have J:i≠j:=fun e=>K (e ▸ present.mpr (Z.here 0))
    have C:=chase ((Z.other u).trans (Z.here u).symm) H
      (u:=u) (w:=v) (n:=q^(b+1+1))
    exact (F.ok (i,x,u) (j,x,v) (i,y,u) (by simp [J]) (by simp [XY]) (by simp [XY])
      (chase E B) (flip C)).2.1 rfl
  have W:=stash_block (by omega:d+1≤a) V
  have :=Z.gain.room.trans ((Nat.pow_le_pow_right (by decide:0<2)
    (show s≤a-(d+1) by omega )).trans W)
  exact Z.cheap.not_ge this

theorem Cheap.old (Z:Cheap F x y P i h n s) (u:ZMod q):
    F.S (i,x,u)∈stash F x (live F x P):=
  stash_old _ _ _ (Z.toSingle.protected u)

end
end Torus.Duplex.Ridge.Flare
