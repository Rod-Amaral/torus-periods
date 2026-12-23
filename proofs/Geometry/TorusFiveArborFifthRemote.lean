import TorusFiveArborFifthSingle
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem dropOne (H:Feasible 3 6 14 z) (E:z (put i x)≡z (put i y) [ZMOD (3:ℤ)^(d+1)]):
    child z i x≡child z i y [ZMOD (3:ℤ)^d]:=by
  rw [Int.modEq_iff_dvd,dy H.lip,Nat.cast_ofNat,pow_succ'] at E
  exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp E)

theorem remote (H:Feasible 3 6 14 z) (D:Cell (child z i) j) (li:l≠i) (R:RowPair 4 z l p)
    (Q:TwoCuts 3 (trim 4 (child z i) j) m)
    (A:z (put i (pt3 j m 0))≡p [ZMOD (3:ℤ)^4]) (B:z (put i x)≡p [ZMOD (3:ℤ)^4])
    (N:¬child z i x≡base (child z i) j m [ZMOD (3:ℤ)^4]):
    ∃r:T,r≠0 ∧ ∀y<3^5,child z i y≡child z i x [ZMOD (3:ℤ)^4] →
      load 5 4 r (child z i) y≤27:=by
  have K:¬z (put i x)≡z (put i (pt3 j m 0)) [ZMOD (3:ℤ)^5]:=
    fun e=>N (dropOne (d:=4) H e)
  obtain ⟨r,Nr,F⟩:=nextMatch li (B.trans A.symm) K
  obtain ⟨t,u,ut,W⟩:=R
  refine ⟨r,Nr,?_⟩
  intro y hy V
  apply hold4 H li ut Nr _ hy
  intro v e w hw
  exact F _ _ _ _ (raiseFive H V)
    (singleShare H D Q li (put_lt v hw) (A.trans (W v e w hw).symm)).symm

theorem noActive (H:Feasible 3 6 14 z) (D:Cell (child z i) j) (G:Cell (child z i) t)
    (li:l≠i) (R:RowPair 4 z l p) (tj:t≠j)
    (A:∀x<3^4,z (pt3 i j x)≡p [ZMOD (3:ℤ)^4]) (B:z (pt3 i t 0)≡p [ZMOD (3:ℤ)^4])
    (F:¬Active (root 3 (trim 4 (child z i) t))):
    ¬Active (root 3 (trim 4 (child z i) j)):=by
  intro V
  have P:0<3^3:=by decide
  have E:child z i (put t 0)≡child z i (put j 0) [ZMOD (3:ℤ)^3]:=
    dropOne (d:=3) H (B.trans (A _ (by decide)).symm)
  obtain ⟨k,u,uk,U⟩:=D.first.duplicate (by decide)
  have C:=G.repeat D tj.symm E F uk U
  have I:=(D.same u k).mpr U
  obtain ⟨m,M⟩:∃m:T,¬base (child z i) j m≡child z i (put t 0) [ZMOD (3:ℤ)^4]:=by
    by_contra! h
    obtain ⟨a,b,L⟩:=V
    exact L ((D.same a b).mp ((h a).trans (h b).symm))
  have Q:=single (m:=m) D tj V (dropOne (d:=3) H ((A _ (put_lt m P)).trans B.symm)) M
  obtain ⟨r,N,L⟩:=remote H D li R Q (A _ (put_lt m P)) B (fun e=>M e.symm)
  have K:Lane (child z i) j k r:=
    ⟨D,N,V,fun x hx=>L _ (put_lt j (put_lt k hx)) ((D.block k hx).trans C.symm)⟩
  have W:Lane (child z i) j u r:=
    ⟨D,N,V,fun x hx=>L _ (put_lt j (put_lt u hx)) (((D.block u hx).trans I).trans C.symm)⟩
  exact Two.impossible (show Two (child z i) j t k u r from
    ⟨K,W,G,tj,uk,I,fun _ hy=>(G.still F hy).trans C,fun _ hy=>L _ (put_lt t hy) (G.still F hy)⟩)

#print axioms remote
#print axioms noActive

end Fifth

end Torus.Pencil.Trio.Reach
