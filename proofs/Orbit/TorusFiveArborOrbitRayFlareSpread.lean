import TorusFiveArborOrbitRayFlareCut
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


variable {A B:Finset (ZMod q)} {Y₀:ZMod q→ℤ}

omit [Fact q.Prime] in
theorem bisect (L:cube Y₀ V d):
    ∃A B:Finset (ZMod q),A⊆V ∧ B⊆V ∧ A.card+B.card=V.card ∧
      cube Y₀ A (d+1) ∧ cube Y₀ B (d+1) ∧
      ∀u∈A,∀v∈B,¬Y₀ u ≡ Y₀ v [ZMOD (2^(d+1):ℕ)]:=by
  let f:=fun v=>dig 2 (2^d) (Y₀ v)
  let A:=V.filter (fun v=>f v=0)
  let B:=V.filter (fun v=>¬f v=0)
  refine ⟨A,B,filter_subset _ _,filter_subset _ _,card_filter_add_card_filter_not _,?_,?_,?_⟩
  · intro u I v J
    rw [pow_succ]
    exact advance (L u (mem_filter.mp I).1 v (mem_filter.mp J).1)
      ((mem_filter.mp J).2.trans (mem_filter.mp I).2.symm)
  · intro u I v J
    rw [pow_succ]
    exact advance (L u (mem_filter.mp I).1 v (mem_filter.mp J).1)
      ((by decide:∀r s:ZMod 2,r≠0→s≠0→ r = s) _ _ (mem_filter.mp J).2 (mem_filter.mp I).2)
  intro u I v J E
  exact (mem_filter.mp J).2 ((digitEq (by decide:0<2)
    (Nat.lt_succ_self d) E.symm).trans (mem_filter.mp I).2)

theorem Patch.one_small (Z:Patch F x y P i j h n s U) (M:2*h≤U.card)
    (L:cube (fun v=>F.h (j,y,v)) A d)
    (K:cube (fun v=>F.h (j,y,v)) B d)
    (H:∀u∈A,∀v∈B,¬F.h (j,y,u) ≡ F.h (j,y,v) [ZMOD (2^d:ℕ)]):
    A.card≤n ∨ B.card≤n:=by
  by_contra! R
  obtain ⟨u,I⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) R.1)
  obtain ⟨v,J⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) R.2)
  let W z:=rare F x i U d (F.h (j,y,z))
  have C:U⊆W u ∪ W v:=by
    intro w T
    by_cases E:F.h (i,x,w) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]
    · exact mem_union_right _ (mem_filter.mpr ⟨T,fun G=>H u I v J (E.symm.trans G)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨T,E⟩)
  have :=(card_le_card C).trans (card_union_le _ _)
  have L₁:(W u).card<h:=Z.few L I R.1
  have K₁:(W v).card<h:=Z.few K J R.2
  omega

theorem Patch.spread (Z:Patch F x y P i j h n s U) (M:2*h≤U.card)
    (e d:ℕ) (H:e+d=a) (V:Finset (ZMod q))
    (L:cube (fun v=>F.h (j,y,v)) V d):V.card≤(e+1)*n:=by
  induction e generalizing d V with
  | zero=>
    rw [zero_add] at H
    rw [H] at L
    rw [zero_add,one_mul]
    exact Z.terminal (by omega) L
  | succ e ih=>
    obtain ⟨A,B,_,_,C,K,T,E⟩:=bisect L
    have H₁:=ih (d+1) (by omega) A K
    have H₂:=ih (d+1) (by omega) B T
    have :=Z.one_small M K T E
    rw [add_mul (e+1),one_mul]
    omega

end
end Torus.Duplex.Ridge.Flare
