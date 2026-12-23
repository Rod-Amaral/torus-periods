import TorusFiveArborOrbitRayShedBit
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


structure Fork (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i:Fin t) (d:ℕ) (s:ZMod 2) : Prop extends Single F x y P i where
  lt:d<a
  agree:F.Sync (live F y P) d
  moved:∀u,tail F x i u≠tail F y i 0→F.bit d i u=s
  otherRows:∀j∈live F y P,i≠j→∀u,F.bit d j u=s
  turns:∃u,F.bit d i u≠s

theorem Single.fork (S:Single F x y P i):∃d s,Fork F x y P i d s:=by
  obtain ⟨u,N⟩:=S.other_side
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by rw [S.high];have :=S.big;omega:1<(live F y P).card) i
  have B:3≤(live F y P).card:=by rw [S.high];have :=S.big;omega
  by_contra Z
  have sync (d:ℕ) (h:d≤a):F.Sync (live F y P) d:=by
    induction d with
    | zero=>intro k _ l _;simp [Int.ModEq]
    | succ d ih=>
      have R:=ih (by omega)
      have A:∀v,tail F x i v≠tail F y i 0→F.bit d i v=F.bit d i u:=
        fun v V=>(S.tie R h J ne.symm V 0).trans (S.tie R h J ne.symm N 0).symm
      have E:∀k∈live F y P,i≠k→∀v,F.bit d k v=F.bit d i u:=
        fun _ K K' v=>(S.tie R h K K' N v).symm
      have L:∀v,F.bit d i v=F.bit d i u:=by
        by_contra! L
        exact Z ⟨d,F.bit d i u,S,h,R,A,E,L⟩
      have Q (m:Ix q t) (hm:m.1∈live F y P):dig 2 (2^d) (F.h m)=F.bit d i u:=by
        rw [R.matching B h m hm]
        by_cases c:i=m.1
        · rw [←c];exact L _
        exact E _ hm c _
      intro k K l M
      rw [pow_succ]
      exact advance (R k K l M) ((Q k K).trans (Q l M).symm)
  exact ne (F.bin_inj S.xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (j,x,0) J (i,x,0) S.mem)))

end
end Torus.Duplex.Ridge.Peel
