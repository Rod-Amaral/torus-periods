import TorusFiveArborOrbitRayGale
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


variable {k:Fin t} {z z':ZMod 2}

theorem Visit.equal (C:Visit F x y P i j) (U:u∈sound F x y i j):
    ((F.h (i,x,u):ℤ):ZMod (q^(b+2)))=F.h (j,y,u):=by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [pow_succ]
  exact advance ((ZMod.intCast_eq_intCast_iff _ _ _).mp
    (opposite C.toSingle C.mem U).symm) (mem_filter.mp U).2.2

theorem Common.full (C:Common F x y P i j d) (U:u∈sound F x y i j) (s:ZMod 2):
    ∃k z,(k=i ∨ k=j) ∧ s=tag F d k z u:=by
  by_contra! L
  have E:tag F d i x u=tag F d i y u:=(by decide:∀r s t:ZMod 2,r≠s → r≠t → s=t)
    _ _ _ (L i x (.inl rfl)) (L i y (.inl rfl))
  have D:tag F d i x u=tag F d j y u:=(by decide:∀r s t:ZMod 2,r≠s → r≠t → s=t)
    _ _ _ (L i x (.inl rfl)) (L j y (.inr rfl))
  have B:=C.query (.inl rfl) (.inl rfl) (.inr rfl) U U U E D
  have xy:=C.xy
  have ij:=C.ne
  exact (F.ok (i,x,u) (i,y,u) (j,y,u) (by simp [xy]) (by simp [ij]) (by simp [ij]) B
    (vertical _ _ _ _)).1 rfl

theorem Common.first (C:Common F x y P i j d) (U:u∈sound F x y i j):
    raw F d i x u=raw F d j y u:=by
  apply (switch x y _ _ C.xy).mp
  intro L
  change tag F d i x u=tag F d j y u at L
  obtain ⟨v,V,N⟩:=exists_mem_ne C.many u
  obtain ⟨k,z,H,D⟩:=C.full V (tag F d i x u)
  have B:=C.query (.inl rfl) (.inr rfl) H U U V L D
  have ij:=C.ne
  have E:=F.ok (i,x,u) (j,y,u) (k,z,v) (by simp [ij]) (by simp [N.symm])
    (by simp [N.symm]) B (Fair.twin (C.toVisit.equal U))
  exact covered (.inl rfl) (.inr rfl) H E

end
end Torus.Duplex.Ridge.Gale
