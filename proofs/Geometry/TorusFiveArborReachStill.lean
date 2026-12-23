import TorusFiveArborReachNearby
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem Deep.mustSpend (D:Deep z i) (G:Deep z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3]):
    ∃k:T,∀x<3^3,27≤late 3 2 (trim 4 z i) k x:=by
  obtain ⟨k,u,N,P⟩:=D.first.duplicate (by decide)
  have A:=D.nearby G li E N P
  have B (j:T) (y:ℕ) (hy:y<3^3):
      trim 4 z i (put j y)≡trim 4 z i (put j 0) [ZMOD (3:ℤ)^2]:=by
    rw [Int.modEq_iff_dvd,(D.deeper j).diff hy (by decide)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide:2≤3)) _
  refine ⟨k,fun x hx=>lateRow N ?_⟩
  intro y hy
  exact ((B k x hx).trans A).trans (B u y hy).symm

/-- A third agreeing cell in another row prevents both cells from varying at the fifth digit. -/
theorem oneStill (H:Feasible 3 6 14 z) (D:Cell (child z i) j) (G:Cell (child z i) t)
    (tj:t≠j) (li:l≠i)
    (P:∀x<3^4,z (pt3 i j x)≡p [ZMOD (3:ℤ)^4]) (Q:z (pt3 i t 0)≡p [ZMOD (3:ℤ)^4])
    (R:∀y<3^4,z (pt3 l m y)≡p [ZMOD (3:ℤ)^4]):
    ¬Active (root 3 (trim 4 (child z i) j)) ∨ ¬Active (root 3 (trim 4 (child z i) t)):=by
  have F:child z i (put j 0)≡child z i (put t 0) [ZMOD (3:ℤ)^3]:=by
    have B:=(P 0 (by decide)).trans Q.symm
    rw [pt3,pt3,Int.modEq_iff_dvd,dy H.lip,Nat.cast_ofNat,pow_succ'] at B
    exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp B)
  by_contra! h
  have M:=D.deep G tj F h.1 h.2
  obtain ⟨k,S⟩:=M.mustSpend (G.deep D tj.symm F.symm h.2 h.1) tj F
  obtain ⟨x,hx,L⟩:=globalBudget H M k
  have A:=S x hx
  have C:=late81 (m:=m) (x:=pt3 j k x) (z:=z) li
    (fun y hy=>(P _ (put_lt k hx)).trans (R y hy).symm)
  omega

#print axioms oneStill

end Torus.Pencil.Trio.Reach
