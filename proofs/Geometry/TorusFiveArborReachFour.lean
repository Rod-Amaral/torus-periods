import TorusFiveArborReachClash
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

open Torus.Pencil.Arbor
open Torus.Pencil.Fuse.Arbor

theorem limit729 (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (Q:∀y<3^4,z (pt3 i j y)≡p [ZMOD (3:ℤ)^4]) (R:RowPair 4 z l q)
    (N:r≠0) (M:∀x y:ℕ,∀p' q':ℤ,p'≡p [ZMOD (3:ℤ)^4] →
      q'≡q [ZMOD (3:ℤ)^4] → matchAt 3 3 0 r ((put l y:ℤ)-put i x) (q'-p')):
    LimitedAt (child z i) j r:=by
  obtain ⟨t,u,ut,W⟩:=R
  have P:=H.restrict i
  refine ⟨⟨⟨P.lip,no_second P.lip P.free V j,
      entryQuiet (a:=3) (n:=11) H flat V li U j⟩,P⟩,N,?_⟩
  intro x hx
  have A:2*3^4≤cross 5 3 r z i (put j x):=
    pairCross li ut 3 4 (fun v e y hy=>M _ _ _ _ (Q x hx) (W v e y hy))
  have C:=load_any (d:=3) H.free (put_lt i (put_lt j hx)) N
  rw [load_step H.lip] at C
  norm_num at C A
  omega

theorem fourth729 (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (A:RowPair 4 z i p) (R:RowPair 4 z l q)
    (E:p≡q [ZMOD (3:ℤ)^3]):p≡q [ZMOD (3:ℤ)^4]:=by
  by_contra v
  obtain ⟨r,N,M⟩:=nextMatch li E v
  obtain ⟨j,k,kj,W⟩:=A
  have D:=limit729 H flat V li U (W j (.inl rfl)) R N M
  have G:=limit729 H flat V li U (W k (.inr rfl)) R N M
  apply clash D G kj
  have B:=(W j (.inl rfl) 0 (by decide)).trans (W k (.inr rfl) 0 (by decide)).symm
  rw [Int.modEq_iff_dvd,dy H.lip,Nat.cast_ofNat,pow_succ'] at B
  exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp B)

#print axioms fourth729

end Torus.Pencil.Trio.Reach
