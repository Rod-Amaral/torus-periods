import TorusFiveArborOrbitRayGaleSecond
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


variable {z:ZMod 2}

theorem Common.round (C:Common F x y P i j d)
    (U:u∈sound F x y i j) (E:raw F d i x u=raw F d i y u) (K:k=i ∨ k=j) (z:ZMod 2):
    raw F d k z u=raw F d i y u:=by
  rcases K with rfl|rfl <;>
    rcases (by decide:∀r s t:ZMod 2,r≠s → t=r ∨ t=s) _ _ z C.xy with rfl|rfl
  · exact E
  · rfl
  · exact (C.second U U).symm
  exact (C.first U).symm.trans E

structure Rise (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t) (d:ℕ) (w:ZMod q):Prop extends Common F x y P i j d where
  lt:d<a
  active:w∈sound F x y i j
  split:raw F d i x w≠raw F d i y w

theorem Visit.rise (C:Visit F x y P i j):∃d w,Rise F x y P i j d w:=by
  by_contra! L
  have E (d:ℕ) (le:d≤a):Common F x y P i j d:=by
    induction d with
    | zero=>exact ⟨C,by simp [Bond,Int.ModEq]⟩
    | succ d ih=>
      have G:=ih (Nat.le_of_succ_le le)
      have V (u) (U:u∈sound F x y i j):raw F d i x u=raw F d i y u:=
        Classical.byContradiction (fun Z=>L d u ⟨G,le,U,Z⟩)
      refine ⟨C,?_⟩
      rintro ⟨k,z,u⟩ I U ⟨l,s,v⟩ J W
      have K:k=i ∨ k=j:=by simpa using I
      have M:l=i ∨ l=j:=by simpa using J
      rw [pow_succ]
      exact advance (G.near K M U W) ((G.round U (V _ U) K z).trans
        ((G.constant U W).trans (G.round W (V _ W) M s).symm))
  obtain ⟨u,U⟩:=card_pos.mp (show 0<(sound F x y i j).card from
    Nat.lt_trans (by decide:0<1) C.many)
  exact C.ne (F.bin_inj C.xy u ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    ((E a le_rfl).near (.inl rfl) (.inr rfl) U U)))

end
end Torus.Duplex.Ridge.Gale
