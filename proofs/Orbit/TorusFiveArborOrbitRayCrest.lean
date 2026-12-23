import TorusFiveArborOrbitRayCurrentGain
namespace Torus.Duplex.Ridge.Crest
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


structure Pair (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t):Prop extends Swap F x y P i j where
  big:100000≤q
  full:(live F y P).card=q

def still (F:Board q a (b+1) t) (x y:ZMod 2) (i:Fin t):Finset (ZMod q):=
  univ.filter (fun u=>tail F x i u=tail F y i 0)

def rest (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t):Finset (Fin t):=
  ((live F y P).erase i).erase j

theorem member : l∈rest F y P i j ↔ l∈live F y P ∧ l≠i ∧ l≠j:=by
  simp only [rest,mem_erase]
  tauto

theorem Pair.base (S:Pair F x y P i j) (H:k=i ∨ k=j):k∈live F y P:=
  present.mpr (S.other H 0)

theorem Pair.regular (S:Pair F x y P i j) (I:l∈live F y P):F.Here l y b P.val:=
  joined S.odd ((by decide:2≤4).trans S.high) I

theorem Pair.calm (S:Pair F x y P i j) (I:l∈live F y P) (u:ZMod q):
    tail F y l u=tail F y l 0:=
  Classical.byContradiction (fun Z=>quiet S.odd ((by decide:3≤4).trans S.high) I ⟨u,0,Z⟩)

theorem Pair.size (S:Pair F x y P i j):(rest F y P i j).card+2=q:=by
  have E:j∈(live F y P).erase i:=mem_erase.mpr ⟨S.ne.symm,S.base (.inr rfl)⟩
  rw [rest,card_erase_of_mem E,card_erase_of_mem (S.base (.inl rfl)),S.full]
  have :=S.big
  omega

theorem Pair.absent (S:Pair F x y P i j) (I:l∈rest F y P i j):F.Away l x b P.val:=by
  have E:{i,j}=live F x P:=by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,S.left,S.right]
    simp [S.low,S.ne]
  rcases (S.here (.inl rfl)).dichotomy S.odd l with H|H
  · have Z:l∈live F x P:=present.mpr (H 0)
    rw [←E] at Z
    simp [(member.mp I).2.1,(member.mp I).2.2] at Z
  exact H

end
end Torus.Duplex.Ridge.Crest
