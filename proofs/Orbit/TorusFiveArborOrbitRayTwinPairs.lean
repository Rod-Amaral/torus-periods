import TorusFiveArborOrbitRayTwinBase
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


abbrev DoubleIndex (v:ℕ):=(Fin v × Fin 2) × Fin 2

theorem side_free {i j k:DoubleIndex v} (A:i≠j) (B:i≠k) (C:j≠k)
    (M:May Prod.snd (fun h:DoubleIndex v=>h.1.2) (fun h=>h.1.1) i j k):i.1≠j.1:=by
  intro E
  have K:i.1=k.1:=M (fun d=>A (Prod.ext E d)) E
  have X:i.2≠j.2:=fun d=>A (Prod.ext E d)
  have Y:i.2≠k.2:=fun d=>B (Prod.ext K d)
  have Z:j.2≠k.2:=fun d=>C (Prod.ext (E.symm.trans K) d)
  omega

theorem sides (g:Fin v × Fin 2→Point)
    (sep:∀i j:Fin v × Fin 2,i.1=j.1→((g i).1:F)=((g j).1:F)→i=j)
    (safe:∀i j l:Fin v × Fin 2,i≠j→i≠l→j≠l→i.1=j.1→¬Line 3 (3^(b+1)) (g i) (g j) (g l)):
    Panel b v (4*v):=by
  refine panel (I:=DoubleIndex v) (f:=g ∘ Prod.fst) (s:=Prod.snd) (e:=fun i=>i.1.2)
    (w:=fun i=>i.1.1) ?_ (by simp [DoubleIndex];omega) (by simp)
  constructor
  · intro i j A D E
    have H:=sep i.1 j.1 D E
    exact ⟨fun T=>A (Prod.ext H T),congrArg Prod.snd H⟩
  intro i j k A B C D E G H
  have X:=side_free A B C E
  exact ⟨Or.inl (fun h=>X (sep i.1 j.1 D h)),
    safe _ _ _ X (side_free B.symm C.symm A H).symm (side_free C A.symm B.symm G) D⟩

theorem specials (U:t≤10):Panel 1 t (4*t):=by
  obtain ⟨e⟩:Nonempty (Fin t ↪ Fin 10):=
    Function.Embedding.nonempty_of_card_le (by simpa using U)
  apply sides (fun i:Fin t×Fin 2=>cell (e i.1,i.2))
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


end Torus.Near.Trit.Twin
