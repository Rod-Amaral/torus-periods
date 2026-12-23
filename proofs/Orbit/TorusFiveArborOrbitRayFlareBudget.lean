import TorusFiveArborOrbitRayFlareSound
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


theorem left_price (S:Single F x y P i) (J:j∈live F y P) (E:i≠j):
    (sound F x y i i).card + (sound F x y i j).card≤(stash F x (live F x P)).card:=by
  let A:=sound F x y i i
  let B:=sound F x y i j
  let f:ZMod q→ZMod (2^a):=fun u=>F.S (i,x,u)
  have D:Disjoint A B:=by
    apply disjoint_left.mpr
    intro u I K
    exact E (Weighted.unique (by have :=S.big;omega) S.mem J
      ((mem_filter.mp I).2.1.symm.trans (mem_filter.mp K).2.1))
  have C:Set.InjOn f (↑(A ∪ B)):=by
    intro u I v _ G
    rcases mem_union.mp I with I|I
    · exact unique_x S S.mem I G
    exact unique_x S J I G
  rw [←card_union_of_disjoint D,←card_image_of_injOn C]
  apply card_le_card
  intro r R
  obtain ⟨u,_,rfl⟩:=mem_image.mp R
  exact stash_old _ _ _ (S.protected u)

theorem right_price (S:Single F x y P i):
    q-1+(sound F x y i i).card≤(stash F y (live F y P)).card:=
  (S.returned (fun _ I=>(mem_filter.mp I).2.1)
    (fun _ I _ _ G=>unique_y S S.mem I G)).trans (Halo.more F y P)

theorem solo (G:Gains q h n s) (S:Single F x y P i):
    q≤(stash F x (live F x P)).card+2*loss h n s:=by
  by_cases C:(stash F x (live F x P)).card<3*q
  · have Z:Cheap F x y P i h n s:=⟨S,G,C⟩
    obtain ⟨j,J,E,L⟩:=Z.supply
    exact L.trans (Nat.add_le_add_right (left_price S J E) _)
  omega

structure Budget (q R:ℕ) [Fact q.Prime]:Prop where
  big:17≤q
  lt:R+8≤2*q
  lone:∀{a b t:ℕ} {F:Board q a (b+1) t} {x y:ZMod 2} {P:ZMod (q^b)} {i:Fin t},
    Single F x y P i→q+1+R≤(stash F x (live F x P)).card+(stash F y (live F y P)).card
  pair:∀{a b t:ℕ} {F:Board q a (b+1) t} {x y:ZMod 2} {P:ZMod (q^b)} {i j:Fin t},
    Swap F x y P i j→(live F y P).card=q→3*q+1+R≤
      (stash F x (live F x P)).card+(stash F y (live F y P)).card

theorem Gains.budget (G:Gains q h n s) (H:R+2*loss h n s<q):Budget q R:=by
  have B:=G.big
  refine ⟨B,by omega,?_,?_⟩
  · intro a b t F x y P i S
    have :=solo G S
    have H₁:=(stash_base (T:=live F y P) (F:=F) S.xy.symm)
    rw [S.high] at H₁
    omega
  intro a b t F x y P i j S _
  have :=(S.price B S.xy).trans (Halo.more F x P)
  have :=(S.price B S.xy.symm).trans (Halo.more F y P)
  omega

end
end Torus.Duplex.Ridge.Flare
