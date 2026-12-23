import TorusFiveArborOrbitRayCrestCover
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


def extras (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t)
    (u:ZMod q):Finset (Fin t):=
  (rest F y P i j).filter (fun l=>u∉blocked F y i j l)

theorem Pair.award (S:Pair F x y P i j):
    q*q≤4000*Current.lost (rest F y P i j) (blocked F y i j):=by
  let L:=fun l=>univ.filter (fun v=>aim F y P i j l i v)
  have D:Current.Data (rest F y P i j) (still F x y i)
      (fun l=>(targets F x y P i j l).card) (blocked F y i j):=
    ⟨S.big,S.size,space _ _ _ _ _ _,fun _ I=>S.charge I⟩
  apply Current.gain D (scale F y i j) L S.labels
    (fun _ I=>(S.slope I).1) (fun _ I=>(S.slope I).2)
  · intro v
    simpa [L] using multiplicity F y P i j i v
  intro l I C
  obtain ⟨v,V⟩:=S.duo I C
  have E:(i,v)∈targets F x y P i j l:=by rw [V];simp
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,(target.mp E).2.2⟩,?_⟩
  have B:=S.cover I
  rw [V] at B
  simpa [offer,S.ne.symm] using B

theorem Pair.bonus (S:Pair F x y P i j):
    q*(q/4000)≤∑u,(extras F y P i j u).card:=by
  have C:Current.lost (rest F y P i j) (blocked F y i j)=∑u,(extras F y P i j u).card:=by
    trans ∑l∈rest F y P i j,((blocked F y i j l)ᶜ).card
    · simp [Current.lost,card_compl,ZMod.card]
    trans ∑l∈rest F y P i j,(univ.filter (fun u=>u∉blocked F y i j l)).card
    · apply sum_congr rfl
      intro l _
      congr 1
      ext
      simp
    simp only [extras,card_filter]
    exact sum_comm
  have B:=S.award
  rw [C] at B
  have H:=Nat.mul_le_mul_left q (Nat.div_mul_le_self q 4000)
  rw [←mul_assoc] at H
  omega

end
end Torus.Duplex.Ridge.Crest
