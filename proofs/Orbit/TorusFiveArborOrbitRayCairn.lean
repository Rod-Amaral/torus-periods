import TorusFiveArborOrbitRayApexPrice
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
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


theorem pinned (S:Single F x y P i) (J:k≠i) (L:e<b)
    (H:F.h (k,x,w) ≡ P.val [ZMOD (q^e:ℕ)]) (u:ZMod q):
    F.h (k,x,u) ≡ F.h (k,x,w) [ZMOD (q^(e+1):ℕ)]:=by
  have B:2<q:=by have :=S.big;omega
  have A:F.Here i x e P.val:=fun v=>baseEq L.le (S.here v)
  have D:=A.transfer H B
  obtain ⟨d,_,R,N,E,_⟩:=(F.sheet univ x).split B (mem_univ i) (mem_univ k) J.symm
  have V:e≤d:=by
    by_contra! h
    exact N w (digitEq (Fact.out:q.Prime).pos h ((A w).trans H.symm))
  rcases V.eq_or_lt with rfl|V
  · rw [pow_succ]
    apply advance ((D u).trans H.symm)
    rcases E u w with G|G
    · have X:=digitEq (Fact.out:q.Prime).pos L ((S.here w).trans (S.here u).symm)
      exact (N u (G.trans X).symm).elim
    exact G
  exact baseEq V ((R u u).symm.trans (R u w))

theorem flight (S:Single F x y P i) (J:j∈live F y P)
    (K:k∉live F y P) (E:F.S (k,y,0)=F.S (j,y,u)) (w:ZMod q):
    ∃e<b,F.h (k,y,0) ≡ P.val [ZMOD (q^e:ℕ)] ∧
      ¬F.h (k,x,w) ≡ P.val [ZMOD (q^e:ℕ)]:=by
  have T:=S.right J u
  have N:¬F.h (k,y,0) ≡ F.h (j,y,u) [ZMOD (q^b:ℕ)]:=
    fun h=>K (present.mpr (h.trans T))
  obtain ⟨e,L,A,B⟩:=Fair.firstDiff N
  refine ⟨e,L,A.trans (baseEq L.le T),?_⟩
  intro H
  have U:k≠i:=fun h=>K (h.symm ▸ S.mem)
  have I:k≠j:=fun h=>K (h.symm ▸ J)
  let f:=fun h=>dig q (q^e) h
  let c:=(0-u)/(f (F.h (k,y,0))-f (F.h (j,y,u)))
  let z:=u+(f (F.h (k,x,w))-f (F.h (j,y,u)))*c
  have R:=pinned S U L H z
  have xy:=S.xy
  apply (F.ok (j,y,u) (k,y,0) (k,x,z) (by simp [I.symm]) (by simp [I.symm])
    (by simp [xy.symm]) (Fair.twin E.symm) ?_).2.2 rfl
  apply Fair.ray (c:=c) A ((baseEq (Nat.le_succ e) R).trans
    (H.trans (baseEq L.le T).symm))
  · exact (mul_div_cancel₀ _ (sub_ne_zero.mpr B)).symm
  rw [digitEq (Fact.out:q.Prime).pos (Nat.lt_succ_self e) R]
  exact add_sub_cancel_left _ _

end
end Torus.Duplex.Ridge.Cairn
