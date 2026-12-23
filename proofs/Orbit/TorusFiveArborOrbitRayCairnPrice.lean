import TorusFiveArborOrbitRayCairnBurden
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


theorem right (S:Single F x y P i) (J:j∈live F y P) (N:i≠j):
    q+(sound F x y i i).card+(sound F x y i j).card≤(vault F y (live F y P)).card+4:=by
  by_cases E:1<(sound F x y i j).card
  · have V:Visit F x y P i j:=⟨S,J,N,E⟩
    obtain ⟨d,w,C⟩:=V.rise
    have H:=C.size
    have R:=loss C
    have B:=burden C
    omega
  have H:=(right_price S).trans (cover _ _ _)
  omega

theorem single (G:Gains q h n s) (S:Single F x y P i):
    3*q≤(vault F x (live F x P)).card+(vault F y (live F y P)).card+4+4*Flare.loss h n s:=by
  have L:=cover F x (live F x P)
  by_cases C:(stash F x (live F x P)).card<3*q
  · have Z:Cheap F x y P i h n s:=⟨S,G,C⟩
    obtain ⟨j,J,N,B⟩:=Z.supply
    have H:=left_price S J N
    have M:=right S J N
    omega
  omega

structure Allow (q R:ℕ) [Fact q.Prime]:Prop where
  big:100000≤q
  lt:R+8≤2*q
  lone:∀{a b t:ℕ} {F:Board q a (b+1) t} {x y:ZMod 2} {P:ZMod (q^b)} {i:Fin t},
    Single F x y P i→q+1+R≤(vault F x (live F x P)).card+(vault F y (live F y P)).card

theorem Allow.old (G:Allow q R):17≤q:=(by decide:17≤100000).trans G.big

theorem permit (G:Gains q h n s) (Q:100000≤q) (M:R+8+4*Flare.loss h n s≤2*q):
    Allow q R:=by
  refine ⟨Q,by omega,?_⟩
  intro a b t F x y P i S
  have :=single G S
  omega

theorem Allow.pair (G:Allow q R) (S:Swap F x y P i j) (H:(live F y P).card=q):
    3*q+1+R≤(vault F x (live F x P)).card+(vault F y (live F y P)).card:=by
  have C:Crest.Pair F x y P i j:=⟨S,G.big,H⟩
  have L:=(Apex.exchange C).trans (Nat.add_le_add (cover _ _ _) (cover _ _ _))
  have :=G.lt
  omega

end
end Torus.Duplex.Ridge.Cairn
