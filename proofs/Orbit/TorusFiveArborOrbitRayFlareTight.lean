import TorusFiveArborOrbitRayFlareAlign
namespace Torus.Duplex.Ridge.Flare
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


theorem Patch.tighten (Z:Patch F x y P i j h n s U) (D:d≤a-s)
    (M:h≤U.card) (K:n<U.card)
    (L:cube (fun v=>F.h (j,y,v)) V d) (B:n<V.card):
    ∃A:Finset (ZMod q),U.card<A.card+h ∧ cube (fun v=>F.h (j,y,v)) A d:=by
  obtain ⟨u,I⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) B)
  let W:=rare F x i U d (F.h (j,y,u))
  have C:W.card<h:=Z.few L I B
  have E:W⊆U:=filter_subset _ _
  have P₁ (v) (J:v∈U\W):F.h (j,y,v) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]:=by
    obtain ⟨T,N⟩:=mem_sdiff.mp J
    exact (Z.matching M K d D v T).symm.trans
      (Classical.byContradiction (fun A=>N (mem_filter.mpr ⟨T,A⟩)))
  exact ⟨U\W,by rw [card_sdiff_of_subset E];omega,fun v J w T=>(P₁ w T).trans (P₁ v J).symm⟩

theorem Patch.tight (Z:Patch F x y P i j h n s U) (M:h+2*n<U.card)
    (d:ℕ) (D:d≤a-s):
    ∃A:Finset (ZMod q),U.card<A.card+h ∧ cube (fun v=>F.h (j,y,v)) A d:=by
  induction d with
  | zero=>exact ⟨U,by have :=Z.gain.basic;omega,by intro v _ w _;simp [Int.ModEq]⟩
  | succ d ih=>
    obtain ⟨V,C,L⟩:=ih (by omega)
    obtain ⟨A,B,_,_,E,K,T,_⟩:=bisect L
    by_cases J:n<A.card
    · exact Z.tighten D (by omega) (by omega) K J
    exact Z.tighten D (by omega) (by omega) T (by omega)

theorem Patch.bound (Z:Patch F x y P i j h n s U):U.card≤loss h n s:=by
  by_contra! R
  unfold loss at R
  have E:2*h≤U.card:=by omega
  have M:h+2*n<U.card:=by nlinarith
  obtain ⟨V,B,L⟩:=Z.tight M (a-s) le_rfl
  have K:=Z.spread E (a-(a-s)) (a-s) (by omega) V L
  have :=K.trans (Nat.mul_le_mul_right n (show a-(a-s)+1≤s+2 by omega))
  omega

end
end Torus.Duplex.Ridge.Flare
