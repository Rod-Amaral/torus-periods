import TorusFiveArborSixthCuts
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

open Fifth

theorem Sheet.bound (D:Sheet z p i r) (k m:T) (hx:x<3^2)
    {w:ℕ×T} (B:w∈Allowed 3 3):
    cross 4 (w.1+5) w.2 z i (pt3 k m x)+3*cross 3 (w.1+3) w.2 (trim 4 z i) k (put m x)+
      27*peak 2 w.1 w.2 (nine z i k m) x≤81:=by
  obtain ⟨d,s⟩:=w
  obtain ⟨L,S⟩:=allowed_iff.mp B
  have G:=put_lt i (put_lt k (put_lt m hx))
  have V (y:ℕ) (hy:y<3^5):load 5 (d+5) s z y≤81:=by
    rcases S with N|N
    · exact load_any D.H.free hy N
    exact top_limit D.H.free (by omega) hy _
  have P:gap 5 (d+5) s z (put i (pt3 k m x))≤81-load 5 (d+5) s z (put i (pt3 k m x)):=by
    apply gap_le
    intro y hy _
    have:=V y hy
    omega
  have U:=V _ G
  have A:=D.gap (put_lt k (put_lt m hx)) (d+3) s
  rw [show 4+1=5 by decide,show d+3+2=d+5 by omega] at A
  have J:=gap_branch D.first.lip k 3 (d+3) (put m x) s
  rw [show 3+1=4 by decide] at J
  have Q:gap 2 d s (nine z i k m) x≤
      gap 2 (d+1) s (trim 2 (child (trim 4 z i) k) m) x:=
    gap_shift (D.slice.after k m).lip (D.slice.third k m) hx d s
  have C:3*gap 2 (d+1) s (trim 2 (child (trim 4 z i) k) m) x≤
      gap 3 (d+3) s (child (trim 4 z i) k) (put m x):=(D.slice.two k m).gap hx (d+1) s
  change load 5 (d+5) s z (put i (pt3 k m x))≤81 at U
  rw [D.flow5 k m hx d] at U P
  dsimp only [peak]
  unfold pt3 at U P ⊢
  omega

theorem Sheet.budget (D:Sheet z p i r) (k m:T):
    ∃x<3^2,laterSum 2 4 5 z i (pt3 k m x)+3*laterSum 2 3 3 (trim 4 z i) k (put m x)≤108:=by
  obtain ⟨x,hx,U⟩:=high_nine (b:=2) (D.minimum9 k m)
  refine ⟨x,hx,?_⟩
  have A:=sum_le_sum (s:=Allowed 3 3) (fun w h=>D.bound k m hx h)
  simp only [peak,sum_add_distrib,←mul_sum,sum_const,allowed_size (p:=3) (by decide:0<3),
    smul_eq_mul] at A
  have V:12≤∑w∈Allowed 3 3,load 2 w.1 w.2 (nine z i k m) x:=
    atom_total (D.minimum9 k m).lip 1 2 x
  norm_num at U
  change 15≤3*∑w∈Allowed 3 3,gap 2 w.1 w.2 (nine z i k m) x at U
  unfold laterSum
  rw [show 2+1=3 by decide]
  omega

#print axioms Sheet.budget

end Sixth

end Torus.Pencil.Trio.Reach
