import TorusFiveArborOrbitRayOrbitSample
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def Blocked (r q:ℕ):Prop:=q.Prime ∧ r<q ∧ ¬Recurrent r q

def Obstruction (r y z c u v l:ℕ):Prop :=
  Window r y z c u v ∧ l∈(guard r).divisors ∧
  Labels r (seed r (grid r y z)*l) u ∧ ¬Labels r (seed r (grid r y z)*l) v

theorem obstruction (R:2≤r) (Y:2<y) (Z:8*r≤z) (Q:q.Prime) (G:r<q)
    (L:close 1 y c) (E:close (32*y) (q^(k+1)) (c*z))
    (W:64*r*(r*(q^A*y)*d)≤q^(k+1)) (V:q^(k+1)+d=r*(p+1)) (D:0<d)
    (P:p.Prime) (B:4096*r+2048≤p) (T:12*q+4≤p) (H:2*(r*q^A)<p)
    (F:¬Saves r q A p):∃u v l:ℕ,Obstruction r y z c u v l:=by
  have K:=scale_sample R (Nat.pow_pos Q.pos) Y Z L E W V
  have J:3≤q^A*y:=le_trans (show 3≤y from Y) (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos))
  have M:¬gap_free r (grid r y z) (p+1-d) (p+1+q^A*d):=by
    intro I
    have :=K.high
    exact F (save_of_gap R Q G P H T (grid_large R Y Z) (by omega) (scale_wide R J B V W).2
      K.base V D I)
  unfold gap_free at M
  push Not at M
  obtain ⟨l,U,S,A⟩:=M
  exact ⟨_,_,l,K,U,S,A⟩

theorem compatible (R:2≤r) (Z:0<z) (D:c≠f)
    (I:Obstruction r y z c u v l) (J:Obstruction r y z f x w h):l≠h:=by
  rintro rfl
  rcases lt_or_gt_of_ne D with H|H
  · exact I.2.2.2 (J.2.2.1.mono (interval_order Z R H I.1 J.1))
  exact J.2.2.2 (I.2.2.1.mono (interval_order Z R H J.1 I.1))
end Torus.High
