import TorusFiveArborOrbitRayDriftRows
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


theorem deposit (H:∀j v,F.S (j,x,v)=F.S (i,x,u) → j∈T) (c:ZMod q):
    F.S (i,x,u)∈stash (rot F c) x T:=by
  apply stash_old
  exact mem_filter.mpr ⟨mem_univ _,i,u-c,by simp [rot,Board.S,move],
    .inr (fun j v V=>H j (v+c) V)⟩

variable {g:Pick t q}

theorem track (A:Track F P i j g c) (odd:2<q) (xy:x≠y) (f:ZMod q):
    Weighted.range F g x⊆stash (rot F f) x (live F x P):=by
  intro r R
  obtain ⟨u,_,rfl⟩:=mem_image.mp R
  let k:=g x u
  have B:=A.rooted x u x
  have C:=A.rooted x u y
  apply deposit
  intro l v V
  by_contra Z
  have W:¬F.Here l x b P.val:=fun h=>Z (present.mpr (h 0))
  have ne:k≠l:=fun e=>W (e ▸ B)
  have E:F.h (k,y,u) ≡ F.h (k,x,u) [ZMOD (q^b:ℕ)]:=(C u).trans (B u).symm
  have N:¬F.h (l,x,v) ≡ F.h (k,x,u) [ZMOD (q^b:ℕ)]:=fun e=>
    W (B.transfer (e.trans (B u)) odd)
  exact (F.ok (k,x,u) (k,y,u) (l,x,v) (by simp [xy]) (by simp [ne]) (by simp [ne])
    (Fair.turned V.symm) (chase E N)).1 rfl

theorem two (S:Swap F x y P i j) (big:17≤q) {m n:ZMod 2} (ne:m≠n) (f:ZMod q):
    2*q≤(stash (rot F f) m (live F m P)).card:=by
  obtain ⟨g,G⟩:=S.trace (.inl rfl)
  obtain ⟨h,H⟩:=S.trace (.inr rfl)
  have N:tail F y i 0≠tail F y j 0:=fun e=>S.ne (Weighted.unique S.odd
    (present.mpr (S.other (.inl rfl) 0)) (present.mpr (S.other (.inr rfl) 0)) e)
  have W:=card_le_card (union_subset (track G S.odd ne f) (track H S.odd ne f))
  rwa [card_union_of_disjoint (G.split H N ne),G.price big ne,H.price big ne,←two_mul] at W

end
end Torus.Duplex.Ridge.Drift
