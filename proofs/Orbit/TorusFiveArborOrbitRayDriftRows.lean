import TorusFiveArborOrbitRayDrift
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


theorem rows (odd:2<q) (H:F.Here i x b P.val) (c:ZMod q):
    live (rot F c) x P=live F x P:=by
  ext j
  rw [present,present]
  change F.h (j,x,0+c) ≡ P.val [ZMOD (q^b:ℕ)] ↔ _
  exact ⟨fun I=>H.transfer I odd 0,fun I=>H.transfer I odd _⟩

theorem turn (M:F.Moves i x b) (c:ZMod q):(rot F c).Moves i x b:=by
  obtain ⟨u,v,N⟩:=M
  refine ⟨u-c,v-c,?_⟩
  simpa [rot,move] using N

theorem stable (M:¬F.Moves i x b) (c:ZMod q):¬(rot F c).Moves i x b:=by
  rintro ⟨u,v,N⟩
  exact M ⟨u+c,v+c,N⟩

theorem quiet_rot (odd:2<q) (I:i∈live F x P) (A:Still F x P) (c:ZMod q):
    Still (rot F c) x P:=by
  intro j J
  rw [rows odd (A i I).1] at J
  exact ⟨fun u=>(A j J).1 (u+c),stable (A j J).2 c⟩

theorem lone (S:Single F x y P i) (c:ZMod q):Single (rot F c) x y P i:=by
  have B:2<q:=by have :=S.big;omega
  exact ⟨S.big,S.xy,by rw [rows B S.here,S.low],by rw [rows B S.other,S.high],
    fun u=>S.here (u+c),turn S.turn c⟩

theorem baseline (I:i∈T) (c:ZMod q):F.S (i,x,c)∈stash (rot F c) x T:=
  mem_filter.mpr ⟨mem_univ _,.inl ⟨i,I,by simp [rot,Board.S,move]⟩⟩

end
end Torus.Duplex.Ridge.Drift
