import TorusFivePackRatio
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

def Agree (h:ℕ) (U V W:ℤ) := (2:ℤ)^h∣V-U ∧ (2:ℤ)^h∣W-U
variable {U V W:ℤ}

theorem Agree.rotate (g:Agree h U V W) : Agree h V W U := by
  refine ⟨?_,by rw [←neg_sub];exact dvd_neg.mpr g.1⟩
  simpa only [sub_sub_sub_cancel_right] using dvd_sub g.2 g.1

theorem Agree.pair (g:Agree h U V W) :
    (2:ℤ)^(h+1)∣V-U ∨ (2:ℤ)^(h+1)∣W-V ∨ (2:ℤ)^(h+1)∣U-W := by
  obtain ⟨⟨x,dx⟩,⟨y,dy⟩⟩ := g
  have v : W-V=2^h*(y-x) := by linear_combination dy-dx
  have w : U-W=2^h*(-y) := by linear_combination -dy
  rw [v,w,dx,pow_succ]
  rcases (show (2:ℤ)∣x ∨ 2∣y-x ∨ 2∣-y by omega) with u|u|u
  · exact .inl (mul_dvd_mul_left _ u)
  · exact .inr (.inl (mul_dvd_mul_left _ u))
  · exact .inr (.inr (mul_dvd_mul_left _ u))

variable {i m o:Group a p}
abbrev OnGrid (t:ℕ) (i m o:Group a p) :=
  Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary t i) (binary t m) (binary t o)

theorem agree_piece (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (e:i.1=m.1) (f:i.1=o.1) (B:OnGrid t i m o)
    (all:Agree h (Cell a t i) (Cell a t m) (Cell a t o))
    (eq:Straight t h b i m o) : Agree (h+b) (Cell a t i) (Cell a t m) (Cell a t o) := by
  have one {u v w:Group a p} (ne:u≠v) (c:u.1=v.1) (d:u.1=w.1) (G:OnGrid t u v w)
      (E:Straight t h b u v w) {j:ℕ} (lt:j<b)
      (g:Agree (h+j) (Cell a t u) (Cell a t v) (Cell a t w))
      (yes:(2:ℤ)^(h+j+1)∣Cell a t v-Cell a t u) :
      Agree (h+j+1) (Cell a t u) (Cell a t v) (Cell a t w) :=
    ⟨yes,Classical.byContradiction fun no =>
      piece_impossible big ne c d G lt ⟨g.2,no⟩ yes E⟩
  have loop (j:ℕ) (le:j≤b) : Agree (h+j) (Cell a t i) (Cell a t m) (Cell a t o) := by
    induction j with
    | zero => exact all
    | succ j ih =>
      have g := ih (by omega)
      rcases g.pair with u|u|u
      · exact one im e f B eq le g u
      · exact (one mo (e.symm.trans f) e.symm B.rotate eq.rotate le g.rotate u).rotate.rotate
      exact (one io.symm f.symm (f.symm.trans e) B.rotate.rotate eq.rotate.rotate le g.rotate.rotate u).rotate
  exact loop b le_rfl

#print axioms agree_piece
end Torus.Interleave
