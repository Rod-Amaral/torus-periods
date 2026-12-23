import TorusFiveArborOrbitRayGaleBurden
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


theorem Visit.floor (C:Visit F x y P i j):
    2*(q-3)+(sound F x y i i).card+(sound F x y i j).card≤2*(stash F y (live F y P)).card:=by
  obtain ⟨d,w,E⟩:=C.rise
  have B:=E.burden
  have R:=E.reserve
  have S:=E.size
  have L:=E.limit
  have M:(bright F x y i j w d).card+(dim F x y i j w d).card=(sound F x y i j).card:=
    card_filter_add_card_filter_not _
  omega

theorem single (G:Gains q h n s) (S:Single F x y P i):
    5*q≤2*((stash F x (live F x P)).card+(stash F y (live F y P)).card)+6+6*loss h n s:=by
  by_cases C:(stash F x (live F x P)).card<3*q
  · have Z:Cheap F x y P i h n s:=⟨S,G,C⟩
    obtain ⟨j,J,N,B⟩:=Z.supply
    have H:=left_price S J N
    by_cases M:1<(sound F x y i j).card
    · have R:Visit F x y P i j:=⟨S,J,N,M⟩
      have :=R.floor
      omega
    have :=right_price S
    omega
  omega

def rate (q:ℕ):ℕ:=q-1+q/4000

theorem full (G:Gains q h n s) (Q:100000≤q) (M:8*loss h n s≤q):
    Drift.Rate q (rate q):=by
  refine ⟨Q,le_rfl,?_⟩
  intro a b t F x y P i S
  have H:=single G S
  unfold rate
  omega

end
end Torus.Duplex.Ridge.Gale
