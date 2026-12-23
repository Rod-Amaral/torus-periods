import TorusFiveArborOrbitRayShedCash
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

variable {k m:ℕ} {h:ℤ} {U:Finset (Fin t)}


structure Trunk (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t))
    (k:ℕ) (h:ℤ):Prop where
  mem:∀i,i∈T ↔ F.h (i,x,0) ≡ h [ZMOD (q^k:ℕ)]
  fixed:∀i∈T,F.Here i x k h

theorem Trunk.fits (G:Trunk F x T k h) (odd:2<q) (E:k+n=b):
    T.card≤q^(n+1):=by
  have B:F.holds x T (q^k):=fun i I u j J v=>(G.fixed i I u).trans (G.fixed j J v).symm
  obtain ⟨_,_,H⟩:=integer_loss odd B (n+1) (by omega)
  omega

theorem Trunk.terminal (G:Trunk F x T b h):T=live F x (h:ZMod (q^b)):=by
  ext i
  rw [G.mem,live,Finset.mem_filter,root,←ZMod.intCast_eq_intCast_iff]
  exact (and_iff_right (mem_univ _)).symm

theorem Trunk.steady (G:Trunk F x T b h):
    ∀i∈live F x (h:ZMod (q^b)),F.Here i x b (h:ZMod (q^b)).val:=by
  intro i I
  have J:i∈T:=by rw [G.terminal];exact I
  exact fun v=>(G.fixed i J v).trans ((G.fixed i J 0).symm.trans (present.mp I))

theorem Trunk.branch (G:Trunk F x T k h) (B:3≤T.card) (K:k≤b)
    {z:ℤ} (V:z ≡ h [ZMOD (q^k:ℕ)]) (E:dig q (q^k) z=c):
    Trunk F x (piece F x T k c) (k+1) z:=by
  have H (i):i∈piece F x T k c ↔ F.h (i,x,0) ≡ z [ZMOD (q^(k+1):ℕ)]:=by
    constructor
    · intro I
      obtain ⟨I,J⟩:=mem_filter.mp I
      rw [pow_succ]
      exact advance (((G.mem i).mp I).trans V.symm) (J.trans E.symm)
    intro I
    exact mem_filter.mpr ⟨(G.mem i).mpr ((baseEq (Nat.le_succ k) I).trans V),
      (digitEq (Fact.out:q.Prime).pos (Nat.lt_succ_self k) I).trans E⟩
  refine ⟨H,?_⟩
  intro i I u
  have A:=(mem_filter.mp I).1
  have J:=F.crowd (P:=h) (by omega:k<b+1) B G.fixed A
  have D:dig q (q^k) (F.h (i,x,u))=dig q (q^k) (F.h (i,x,0)):=by
    by_contra Z;exact J ⟨u,0,Z⟩
  rw [pow_succ]
  exact advance ((G.fixed i A u).trans V.symm) (D.trans (((mem_filter.mp I).2).trans E.symm))

end
end Torus.Duplex.Ridge.Peel
