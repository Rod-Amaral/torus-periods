import TorusFiveArborLockHinge
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Hinge.split (C:F.Hinge i j k x y P) :
    ∃d v,d<a ∧ F.Sync {i,j,k} d ∧ F.bit d i 0≠F.bit d k v:=by
  by_contra! R
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,C.ij,C.ik,C.jk]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hk:k∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have H:=ih (by omega)
      have I:=C.flat H big h hi hj hk 0
      have K (v):F.bit d i 0=F.bit d k v:=R d v h H
      have Q (m:Ix 3 t) (hm:m.1∈T):dig 2 (2^d) (F.h m)=F.bit d i 0:=by
        rw [H.matching big h m hm]
        simp only [T,mem_insert,mem_singleton] at hm
        rcases hm with e|e|e
        · rw [e,←(I _).1]
        · rw [e,←(I _).2]
        rw [e,←K]
      intro m hm n hn
      rw [pow_succ]
      exact advance (H m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact C.ij (F.bin_inj C.xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) hi (j,x,0) hj)))

theorem Board.Sync.more (H:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (hi:i∈T) (hk:k∈T) (ik:i≠k) (xy:x≠y)
    (A:F.Inside i x P) (K:F.Inside k x P) (L:F.Inside k y P)
    (N:F.bit d i 0≠F.bit d k v) (E:F.bit d k 0=F.bit d i 0):
    3≤(F.plots x P).card:=by
  have I:F.S (i,x,0)∈F.plots x P:=mem_filter.mpr ⟨mem_univ _,.inr ⟨i,rfl,A 0⟩⟩
  have W (u):F.S (k,x,u)∈F.plots x P:=
    F.plotsBill x P (mem_union_left _ (Board.paired_pool xy K L u))
  have B:F.S (i,x,0)≠F.S (k,x,0):=fun e=>ik (F.bin_inj xy 0 e)
  have D (l) (hl:l∈T) (J:F.bit d l 0=F.bit d i 0):F.S (l,x,0)≠F.S (k,x,v):=by
    intro e
    have Q:=digitEq (by decide:0<2) lt ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)
    rw [H.matching big lt (l,x,0) hl,H.matching big lt (k,x,v) hk] at Q
    exact N (J.symm.trans Q)
  have R:({F.S (i,x,0),F.S (k,x,0),F.S (k,x,v)}:Finset (ZMod (2^a)))⊆F.plots x P:=
    insert_subset I (insert_subset (W 0) (singleton_subset_iff.mpr (W v)))
  simpa [B,D i hi rfl,D k hk E] using card_le_card R

theorem Board.Hinge.six (C:F.Hinge i j k x y P) (E:F.E (i,x,0)=F.E (k,y,0)):
    6≤(F.plots x P).card+(F.plots y P).card:=by
  obtain ⟨d,v,lt,H,N⟩:=C.split
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,C.ij,C.ik,C.jk]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hk:k∈T:=by simp [T]
  have W:=(C.flat H big lt hi hj hk 0 0).2
  have B:=(H.align (by decide) big lt C.xy hi hk E).symm
  have K:F.Inside k x P:=Board.inside_iff.mpr C.K
  have L:F.Inside k y P:=Board.inside_iff.mpr C.L
  have X:=H.more big lt hi hk C.ik C.xy (Board.inside_iff.mpr C.X) K L N B
  have Y:=H.more big lt hj hk C.jk C.xy.symm (Board.inside_iff.mpr C.Y) L K
    (v:=v) (fun e=>N (W.trans e)) (B.trans W)
  omega

end
end Torus.Duplex.Ridge
