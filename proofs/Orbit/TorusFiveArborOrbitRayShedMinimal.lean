import TorusFiveArborOrbitRayShedBonus
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem Fork.zero (R:Fork F x y P i d s) (U:u∈splitOff F i d s)
    (H:(pool F y P).card≤q):u=0:=by
  by_contra Z
  let V:=(live F y P).image (fun j=>F.S (j,y,0))
  have C:V.card=q:=by unfold V;rw [card_image_of_injective _ (F.bin_inj R.xy.symm 0),R.high]
  have D:F.S (i,y,u)∉V:=by
    intro I
    obtain ⟨j,_,E⟩:=mem_image.mp I
    have B:=R.toSingle.static (R.stationary U) E
    subst j
    exact Z (R.unshared U E.symm)
  have G:insert (F.S (i,y,u)) V⊆pool F y P:=by
    intro r W
    rcases mem_insert.mp W with rfl|K
    · exact pool_all F y P i u (fun _ _ h=>
        (R.toSingle.static (R.stationary U) h).symm ▸ R.toSingle.mem)
    obtain ⟨j,J,rfl⟩:=mem_image.mp K
    exact pool_zero J
  have E:=card_le_card G
  rw [card_insert_of_notMem D,C] at E
  omega

theorem Single.minimal (S:Single F x y P i)
    (H:(pool F x P).card+(pool F y P).card≤q+3):
    (pool F x P).card=3 ∧ (pool F y P).card=q ∧
    ∀u,tail F x i u=tail F y i 0 ↔ u=0:=by
  have V:=S.three
  have W:=base (F:=F) (P:=P) S.xy.symm
  rw [S.high] at W
  obtain ⟨d,s,R⟩:=S.fork
  obtain ⟨v,V'⟩:=R.turns
  have U:v∈splitOff F i d s:=mem_filter.mpr ⟨mem_univ _,V'⟩
  have J:=R.zero U (by omega)
  have A:=card_pos.mpr ⟨v,U⟩
  refine ⟨by omega,by omega,fun u=>⟨fun E=>?_,fun G=>?_⟩⟩
  · by_cases X:F.bit d i u=s
    · have :=R.next_cost E X;omega
    exact R.zero (mem_filter.mpr ⟨mem_univ _,X⟩) (by omega)
  rw [G];exact (congrArg (tail F x i) J.symm).trans (R.stationary U)

end
end Torus.Duplex.Ridge.Peel
