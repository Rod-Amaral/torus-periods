import TorusFiveArborReachBase
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem TwoCuts.gap (D:TwoCuts n z i) (hx:x<3^n) (d:ℕ) (s:T):
    3*Pencil.gap n d s (trim n z i) x≤Pencil.gap (n+1) (d+2) s z (put i x):=by
  have U:=gap_shift (cut_lip (Lip.sub D.lip i) D.Q) D.R hx d s
  have V:=gap_shift (Lip.sub D.lip i) D.Q hx (d+1) s
  exact (Nat.mul_le_mul_left 3 (U.trans V)).trans (gap_branch D.lip i n (d+2) x s)

theorem Deep.bound (D:Deep z i) (k:T) (hx:x<3^3)
    {w:ℕ×T} (B:w∈Allowed 3 4):
    cross 4 (w.1+4) w.2 z i (put k x)+3*cross 3 (w.1+2) w.2 (trim 4 z i) k x+
      9*peak 3 w.1 w.2 (inside z i k) x≤81:=by
  obtain ⟨d,s⟩:=w
  obtain ⟨L,S⟩:=allowed_iff.mp B
  have G:=put_lt i (put_lt k hx)
  have V (y:ℕ) (hy:y<3^5):load 5 (d+4) s z y≤81:=by
    rcases S with N|N
    · exact load_any D.H.free hy N
    exact top_limit D.H.free (by omega) hy _
  have P:gap 5 (d+4) s z (put i (put k x))≤81-load 5 (d+4) s z (put i (put k x)):=by
    apply gap_le
    intro y hy _
    have:=V y hy
    omega
  have U:=V _ G
  have A:=D.gap (put_lt k hx) (d+2) s
  rw [show 4+1=5 by decide,show d+2+2=d+4 by omega] at A
  have C:3*gap 3 d s (inside z i k) x≤gap 4 (d+2) s (trim 4 z i) (put k x):=
    (D.deeper k).gap hx d s
  rw [D.count k hx d] at U P
  dsimp only [peak]
  omega

def late (n d:ℕ) (z:ℕ→ℤ) (i:T) (x:ℕ):ℕ:=
  ∑ w∈Allowed 3 4,cross n (w.1+d) w.2 z i x

theorem Deep.budget (D:Deep z i) (k:T):
    ∃x<3^3,late 4 4 z i (put k x)+3*late 3 2 (trim 4 z i) k x≤99:=by
  obtain ⟨x,hx,U⟩:=gap27 (b:=3) (D.inner k)
  refine ⟨x,hx,?_⟩
  have A:=sum_le_sum (s:=Allowed 3 4) (fun w h=>D.bound k hx h)
  simp only [peak,sum_add_distrib,←mul_sum,sum_const,allowed_size (p:=3) (by decide:0<4),
    smul_eq_mul] at A
  have V:54≤∑w∈Allowed 3 4,load 3 w.1 w.2 (inside z i k) x:=atom_total (D.inner k).lip 2 3 x
  change 16≤∑w∈Allowed 3 4,gap 3 w.1 w.2 (inside z i k) x at U
  unfold late
  omega

#print axioms Deep.bound
#print axioms Deep.budget

end Torus.Pencil.Trio.Reach
