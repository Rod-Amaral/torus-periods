import TorusFiveArborOrbitRayDriftWidth
namespace Torus.Duplex.Ridge.Gale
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


variable {m:Fin t} {z z':ZMod 2}

def raw (F:Board q a (b+1) t) (d:ℕ) (i:Fin t) (x:ZMod 2) (u:ZMod q):ZMod 2:=
  dig 2 (2^d) (F.h (i,x,u))

def tag (F:Board q a (b+1) t) (d:ℕ) (i:Fin t) (x:ZMod 2) (u:ZMod q):ZMod 2:=
  x-raw F d i x u

structure Visit (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t):Prop extends Single F x y P i where
  mem:j∈live F y P
  ne:i≠j
  many:1<(sound F x y i j).card

structure Common (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t) (d:ℕ):Prop extends Visit F x y P i j where
  bond:Bond F {i,j} (fun u=>u∈sound F x y i j) d

theorem Common.near (C:Common F x y P i j d)
    (I:k=i ∨ k=j) (J:l=i ∨ l=j) (U:u∈sound F x y i j) (V:v∈sound F x y i j):
    F.h (k,z,u) ≡ F.h (l,z',v) [ZMOD (2^d:ℕ)]:=
  C.bond (k,z,u) (by simpa using I) U (l,z',v) (by simpa using J) V

omit [Fact q.Prime] in
theorem align {r s t:ℤ} {x y z:ZMod 2}
    (H:s ≡ r [ZMOD (2^d:ℕ)]) (L:t ≡ r [ZMOD (2^d:ℕ)])
    (E:x-dig 2 (2^d) r=y-dig 2 (2^d) s) (D:x-dig 2 (2^d) r=z-dig 2 (2^d) t):
    Line 2 (2^a) (loc x r) (loc y s) (loc z t):=by
  apply Fair.ray (c:=1) H L
  · linear_combination -E
  linear_combination -D

theorem Common.query (C:Common F x y P i j d)
    (I:k=i ∨ k=j) (J:l=i ∨ l=j) (M:m=i ∨ m=j) (U:u∈sound F x y i j)
    (V:v∈sound F x y i j) (W:w∈sound F x y i j) {s:ZMod 2}
    (E:tag F d k z u=tag F d l z' v) (D:tag F d k z u=tag F d m s w):
    Line 2 (2^a) (loc z (F.h (k,z,u))) (loc z' (F.h (l,z',v))) (loc s (F.h (m,s,w))):=
  align (C.near J I V U) (C.near M I W U) E D

end
end Torus.Duplex.Ridge.Gale
