import TorusFiveArborOrbitRayCrestBonus
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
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


theorem slide (c:ZMod q) {i j k:ℤ}
    (H:Line q n (loc u i) (loc v j) (loc w k)):
    Line q n (loc (u+c) i) (loc (v+c) j) (loc (w+c) k):=by
  obtain ⟨r,s,a,b,A,B,C,D⟩:=H
  have E (v:ZMod q): ((v+c).val:ℤ)-(u+c).val ≡ (v.val:ℤ)-u.val [ZMOD q]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp
  exact ⟨r,s,a,b,(E _).trans A,B,(E _).trans C,D⟩

def move (c:ZMod q) (i:Ix q t):Ix q t:=(i.1,i.2.1,i.2.2+c)

theorem inject (c:ZMod q):Function.Injective (move (t:=t) c):=by
  rintro ⟨i,x,u⟩ ⟨j,y,v⟩ E
  simpa [move] using E

def rot (F:Board q a (b+1) t) (c:ZMod q):Board q a (b+1) t where
  h:=fun i=>F.h (move c i)
  ok:=fun i j k ij ik jk L M=>F.ok (move c i) (move c j) (move c k)
    ((inject c).ne ij) ((inject c).ne ik) ((inject c).ne jk) L (slide c M)

def fee (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)):ℕ:=
  ∑u,(stash (rot F u) x T).card

end
end Torus.Duplex.Ridge.Drift
