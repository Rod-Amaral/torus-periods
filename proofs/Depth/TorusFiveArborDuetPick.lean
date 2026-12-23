import TorusFiveArborDuetHigh
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

theorem mass_child (M:3*q<groupSize 3 (m+1) f A):
    ∃i:F,q<groupSize 3 m (f ∘ put i) A:=by
  by_contra! R
  rw [sizes] at M
  have P:=sum_le_sum (s:=univ) (fun i _=>R i)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at P
  exact M.not_ge P

theorem Binary.near (G:Binary m f A B) (N:A≠B) (J:6*q<3^m)
    (Q:groupSize 3 m f B≤q):Near 3 m f A:=by
  rw [away_near]
  have E:=away_sum 3 m f A
  have V:=G.total N
  omega

theorem Scene.pick (S:Scene a (t+1) D (n+1) z f A B)
    (J:6*q<3^(a+t+2)) (M:3*q<groupSize 3 (a+t+3) f A)
    (N:3*q<groupSize 3 (a+t+3) f B):
    ∃i:F,q<groupSize 3 (a+t+2) (f ∘ put i) A ∧ q<groupSize 3 (a+t+2) (f ∘ put i) B:=by
  by_contra! R
  obtain ⟨l,L⟩:=mass_child M
  obtain ⟨i,I⟩:=mass_child N
  have V:=(S.colors.down l).near S.ne J (R l L)
  have W:=(S.colors.down i).swap.near S.ne.symm J (le_of_not_gt (fun U=>I.not_ge (R i U)))
  exact S.ne (match_canopy S.proof S.tint (S.free B) S.depth V (near_canopy (by decide) W))

end Torus.Pencil.Arbor.Depth.Duet
