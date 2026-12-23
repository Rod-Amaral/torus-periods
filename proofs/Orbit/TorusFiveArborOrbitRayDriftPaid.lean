import TorusFiveArborOrbitRayDriftCredit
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


variable {m p:ℕ}

def amount (F:Board q a (b+1) t) (x y:ZMod 2) (T W:Finset (Fin t)) (u:ZMod q):ℕ:=
  (stash (rot F u) x T).card+(stash (rot F u) y W).card

def paid (F:Board q a (b+1) t) (x y:ZMod 2) (T W:Finset (Fin t)) (R m:ℕ):Prop:=
  ∃p,q*p≤fee F x T+fee F y W ∧ price q R m (T.card+W.card) p

theorem swap (F:Board q a (b+1) t):
    paid F x y T W R m↔paid F y x W T R m:=by
  unfold paid
  rw [add_comm (fee F x T),add_comm T.card]

theorem uniform (A:∀u,p≤amount F x y T W u):
    q*p≤fee F x T+fee F y W:=by
  have B:=sum_le_sum (s:=univ) (fun u _=>A u)
  unfold amount at B
  rwa [sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib] at B

theorem average (H:∀u,price q R m (T.card+W.card) (amount F x y T W u)):
    paid F x y T W R m:=by
  obtain ⟨u,_,M⟩:=exists_min_image univ (amount F x y T W) univ_nonempty
  exact ⟨_,uniform (fun v=>M v (mem_univ _)),H u⟩

theorem base (xy:x≠y):
    q*(T.card+W.card)≤fee F x T+fee F y W:=
  uniform (fun _=>Nat.add_le_add (stash_base xy) (stash_base xy.symm))

structure Rate (q R:ℕ) [Fact q.Prime]:Prop where
  big:100000≤q
  bound:R≤q-1+q/4000
  singleton:∀{a b t:ℕ} {F:Board q a (b+1) t} {x y:ZMod 2} {P:ZMod (q^b)} {i:Fin t},
    Single F x y P i→q+1+R≤(stash F x (live F x P)).card+(stash F y (live F y P)).card

theorem Rate.lt (G:Rate q R):R+8≤2*q:=by have :=G.big; have :=G.bound;omega

theorem Rate.old (G:Rate q R):17≤q:=(by decide:17≤100000).trans G.big

end
end Torus.Duplex.Ridge.Drift
