import TorusFiveArborOrbitRayCrestTrack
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


theorem Pair.permute (S:Pair F x y P i j) (u:ZMod q):
    (u∈still F x y i ∧ tail F x i u=tail F y i 0 ∧ tail F x j u=tail F y j 0) ∨
    (u∈(still F x y i)ᶜ ∧ tail F x i u=tail F y j 0 ∧ tail F x j u=tail F y i 0):=by
  obtain ⟨k,R,A⟩:=S.choose (.inl rfl) u
  obtain ⟨l,T,B⟩:=S.choose (.inr rfl) u
  have C:tail F y i 0≠tail F y j 0:=
    fun e=>S.ne (Weighted.unique S.odd (S.base (.inl rfl)) (S.base (.inr rfl)) e)
  have D:k≠l:=fun e=>C (A.symm.trans (by rwa [e]))
  rcases R with rfl|rfl <;> rcases T with rfl|rfl
  · exact (D rfl).elim
  · exact .inl ⟨mem_filter.mpr ⟨mem_univ _,A⟩,A,B⟩
  · exact .inr ⟨mem_compl.mpr (fun I=>C ((mem_filter.mp I).2.symm.trans B)),B,A⟩
  exact (D rfl).elim

theorem Pair.static (S:Pair F x y P i j) (H:k=i ∨ k=j) (I:u∈still F x y i):
    ((F.h (k,x,u):ℤ):ZMod (q^(b+2)))=F.h (k,y,u):=by
  apply S.full_match H H
  rcases S.permute u with ⟨_,A,B⟩|⟨N,_⟩
  · exact H.elim (fun h=>by rw [h];exact A) (fun h=>by rw [h];exact B)
  exact (mem_compl.mp N I).elim

theorem Pair.moving (S:Pair F x y P i j) (H:k=i ∨ k=j) (J:l=i ∨ l=j) (N:k≠l)
    (I:u∈(still F x y i)ᶜ):tail F x k u=tail F y l 0:=by
  rcases S.permute u with ⟨M,_⟩|⟨_,A,B⟩
  · exact (mem_compl.mp I M).elim
  rcases H with rfl|rfl <;> rcases J with rfl|rfl
  · exact (N rfl).elim
  · exact A
  · exact B
  exact (N rfl).elim

end
end Torus.Duplex.Ridge.Crest
