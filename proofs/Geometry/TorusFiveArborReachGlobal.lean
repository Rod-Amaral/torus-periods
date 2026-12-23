import TorusFiveArborReachEntry
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem globalBound (H:Feasible 3 6 14 z) (D:Deep (child z i) j) (k:T) (hx:x<3^3)
    {w:ℕ×T} (B:w∈Allowed 3 4):
    cross 5 (w.1+4) w.2 z i (pt3 j k x)+
      9*cross 3 (w.1+2) w.2 (trim 4 (child z i) j) k x+
      27*peak 3 w.1 w.2 (inside (child z i) j k) x≤243:=by
  obtain ⟨d,s⟩:=w
  obtain ⟨L,S⟩:=allowed_iff.mp B
  have G:=put_lt i (put_lt j (put_lt k hx))
  have V (y:ℕ) (hy:y<3^6):load 6 (d+4) s z y≤243:=by
    rcases S with N|N
    · exact load_any H.free hy N
    exact top_limit H.free (by omega) hy _
  have P:gap 6 (d+4) s z (put i (put j (put k x)))≤243-load 6 (d+4) s z (put i (put j (put k x))):=by
    apply gap_le
    intro y hy _
    have:=V y hy
    omega
  have U:=V _ G
  have J:=gap_branch H.lip i 5 (d+4) (put j (put k x)) s
  rw [show 5+1=6 by decide] at J
  have A:=D.gap (put_lt k hx) (d+2) s
  rw [show 4+1=5 by decide,show d+2+2=d+4 by omega] at A
  have C:3*gap 3 d s (inside (child z i) j k) x≤gap 4 (d+2) s (trim 4 (child z i) j) (put k x):=
    (D.deeper k).gap hx d s
  rw [load_step H.lip,D.count k hx d] at U P
  dsimp only [peak,pt3]
  omega

theorem globalBudget (H:Feasible 3 6 14 z) (D:Deep (child z i) j) (k:T):
    ∃x<3^3,late 5 4 z i (pt3 j k x)+9*late 3 2 (trim 4 (child z i) j) k x≤297:=by
  obtain ⟨x,hx,U⟩:=gap27 (b:=3) (D.inner k)
  refine ⟨x,hx,?_⟩
  have A:=sum_le_sum (s:=Allowed 3 4) (fun w h=>globalBound H D k hx h)
  simp only [peak,sum_add_distrib,←mul_sum,sum_const,allowed_size (p:=3) (by decide:0<4),
    smul_eq_mul] at A
  have V:54≤∑w∈Allowed 3 4,load 3 w.1 w.2 (inside (child z i) j k) x:=
    atom_total (D.inner k).lip 2 3 x
  change 16≤∑w∈Allowed 3 4,gap 3 w.1 w.2 (inside (child z i) j k) x at U
  unfold late
  omega

theorem late81 (N:l≠i) (P:∀y<3^4,z (put i x)≡z (put l (put m y)) [ZMOD (3:ℤ)^4]):
    81≤late 5 4 z i x:=by
  apply le_trans _ (oneWay_sum z i l 5 4 x)
  rw [sum_digits 3 4]
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ m))
  exact le_trans (show 81≤∑_∈range (3^4),1 by simp)
    (sum_le_sum (fun y hy=>oneWay_pos N (P y (mem_range.mp hy))))

#print axioms globalBudget
#print axioms late81

end Torus.Pencil.Trio.Reach
