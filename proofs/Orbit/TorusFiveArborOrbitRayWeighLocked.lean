import TorusFiveArborOrbitRayWeighSwitch
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem quiet (odd:2<q) (high:3≤(live F x P).card) (I:i∈live F x P):
    ¬F.Moves i x b:=
  F.crowd (Nat.lt_succ_self b) high (fun _ J=>joined odd (by omega) J) I

theorem locked (odd:2<q) (xy:x≠y) (R:Change F i y x P)
    (low:(live F x P).card≤2) (high:4≤(live F y P).card):False:=by
  let U:=live F y P \ live F x P
  have two:1<U.card:=by
    have h:(live F y P).card≤U.card+(live F x P).card:=card_le_card_sdiff_add_card
    omega
  obtain ⟨j,J,k,K,ne⟩:=one_lt_card.mp two
  have G (l) (L:l∈U):F.Here l y b P.val ∧ F.Away l x b P.val ∧
      ¬F.Moves l y b ∧ i≠l:=by
    obtain ⟨v,w⟩:=mem_sdiff.mp L
    have m:=(R.right.dichotomy odd l).resolve_left (fun h=>w (present.mpr (h 0)))
    exact ⟨joined odd (by omega) v,m,quiet odd (by omega) v,fun e=>m 0 (e ▸ R.right 0)⟩
  obtain ⟨C,D,N,ij⟩:=G j J
  obtain ⟨L,V,W,ik⟩:=G k K
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,ij,ik,ne]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hk:k∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro u _ v _;simp [Int.ModEq]
    | succ d ih=>
      have B:=ih (by omega)
      have I:=forced odd B big h hj hi ij.symm xy.symm C D N R
      have A:=forced odd B big h hk hi ik.symm xy.symm L V W R
      have E:=B.bridge big h odd hj hk ne xy.symm C D L ((I 0).trans (A 0).symm)
      have Z (w:Ix q t) (hw:w.1∈T):dig 2 (2^d) (F.h w)=F.bit d j 0:=by
        rw [B.matching big h w hw,E w.2.2]
        simp only [T,mem_insert,mem_singleton] at hw
        rcases hw with e|e|e
        · rw [e,I]
        · rw [e]
        rw [e,A,I]
      intro u hu v hv
      rw [pow_succ]
      exact advance (B u hu v hv) ((Z _ hu).trans (Z _ hv).symm)
  exact ne (F.bin_inj xy.symm 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (j,y,0) hj (k,y,0) hk)))

end
end Torus.Duplex.Ridge.Weighted
