import TorusFiveArborOrbitRayForm
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}
local notation "F" => ZMod 3
open Digits Duplex

abbrev Tile:=Fin 10 × Fin 2

def ax (i:Tile):Fin 3:=if i.1=0 then Partial.row i.2 else
  ⟨((i.1.val-1)/3+1+i.2.val)%3,Nat.mod_lt _ (by decide)⟩

def lo (i:Tile):Fin (3^1):=if i.1=0 then Partial.row i.2 else
  ⟨(i.1.val-1)/3,by omega⟩

def hi (i:Tile):ℕ:=if i.1=0 then 0 else
  if i.2=0 then (i.1.val-1)%3 else (4-(i.1.val-1)%3)%3

def cell (i:Tile):Point:=pack 3 1 (ax i) (lo i) (hi i)

theorem tile_sep : ∀u:Fin 10,∀x y:Fin 2,ax (u,x)=ax (u,y)→x=y:=by decide +kernel

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem tile_test : ∀u:Fin 10,∀x y:Fin 2,∀v:Fin 10,∀a:Fin 2,x≠y→u≠v→
    det3 (ax (u,x)) (ax (u,y)) (ax (v,a))
      (lo (u,x)).val (lo (u,y)).val (lo (v,a)).val →
    lo (u,x) = lo (u,y) ∧ ¬det3 (ax (u,x)) (ax (u,y)) (ax (v,a))
      (hi (u,x)) (hi (u,y)) (hi (v,a)):=by
  unfold det3
  decide +kernel

theorem low_test (i j k:Tile) (L:Line 3 9 (cell i) (cell j) (cell k)):
    det3 (ax i) (ax j) (ax k) (lo i).val (lo j).val (lo k).val:=by
  have H:Line 3 3 (cell i) (cell j) (cell k):=by
    obtain ⟨a,b,c,d,P,Q,R,S⟩:=L
    exact ⟨a,b,c,d,P,Int.ModEq.of_dvd (by decide) Q,R,Int.ModEq.of_dvd (by decide) S⟩
  have K:=(plane_line Nat.prime_three _ _ _).mp H
  unfold det3
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simpa [cell,pack,show (3:F)=0 by decide] using K

theorem specials (U:t≤10):Form 1 t (2*t):=by
  obtain ⟨e⟩:Nonempty (Fin t ↪ Fin 10):=
    Function.Embedding.nonempty_of_card_le (by simpa using U)
  apply form (I:=Fin t × Fin 2) (fun i=>cell (e i.1,i.2)) Prod.fst
    (by simp [mul_comm]) (by simp)
  · rintro ⟨u,x⟩ ⟨v,y⟩ (E:u=v) Y
    subst v
    have Q:(ax (e u,x)).val ≡ (ax (e u,y)).val [MOD 3]:=by
      have W:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp Y
      exact Int.natCast_modEq_iff.mp W
    congr 1
    exact tile_sep _ _ _ (Fin.ext (Q.eq_of_lt_of_lt (ax (e u,x)).isLt (ax (e u,y)).isLt))
  rintro ⟨u,x⟩ ⟨v,y⟩ ⟨w,z⟩ A B C (E:u=v) L
  subst v
  have K:x≠y:=fun J=>A (by rw [J])
  have M:u≠w:=by rintro rfl;simp at B C;omega
  obtain ⟨E,N⟩:=tile_test (e u) x y (e w) z K (e.injective.ne M)
    (low_test (e u,x) (e u,y) (e w,z) L)
  have D:ax (e u,x)≠ax (e u,y):=fun G=>K (tile_sep _ _ _ G)
  have P:=flat L
  change Flat 3 (3^(1+1):ℕ) (cell (e u,x)) (cell (e u,y)) (cell (e w,z)) at P
  unfold cell at P
  rw [←E] at P
  have G:=code Nat.prime_three (by decide:1≤1+1) P D
  rw [←G] at P
  exact N (high P)

end Torus.Near.Trit
