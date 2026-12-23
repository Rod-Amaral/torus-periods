import TorusFiveArborOrbitRayCrestMove
namespace Torus.Duplex.Ridge.Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def scale (F:Board q a (b+1) t) (y:ZMod 2) (i j l:Fin t):ZMod q:=
  (tail F y l 0-tail F y i 0)/(tail F y j 0-tail F y i 0)

theorem Pair.separate (S:Pair F x y P i j) (I:k∈live F y P) (J:l∈live F y P) (N:k≠l):
    tail F y k 0-tail F y l 0≠0:=
  sub_ne_zero.mpr (fun e=>N (Weighted.unique S.odd I J e))

theorem Pair.swap (S:Pair F x y P i j) (l:Fin t):
    scale F y j i l=1-scale F y i j l:=by
  have E:=S.separate (S.base (.inl rfl)) (S.base (.inr rfl)) S.ne
  have H:=S.separate (S.base (.inr rfl)) (S.base (.inl rfl)) S.ne.symm
  unfold scale
  field_simp
  ring

theorem Pair.slope (S:Pair F x y P i j) (I:l∈rest F y P i j):
    scale F y i j l≠0 ∧ scale F y i j l≠1:=by
  obtain ⟨A,B,C⟩:=member.mp I
  have E:=S.separate (S.base (.inr rfl)) (S.base (.inl rfl)) S.ne.symm
  have H:=S.separate A (S.base (.inl rfl)) B
  have R:=S.separate A (S.base (.inr rfl)) C
  have V:scale F y j i l≠0:=div_ne_zero R
    (S.separate (S.base (.inl rfl)) (S.base (.inr rfl)) S.ne)
  rw [S.swap] at V
  exact ⟨div_ne_zero H E,(sub_ne_zero.mp V).symm⟩

theorem Pair.labels (S:Pair F x y P i j):
    Set.InjOn (scale F y i j) (↑(rest F y P i j)):=by
  intro l L k R D
  have E:=S.separate (S.base (.inr rfl)) (S.base (.inl rfl)) S.ne.symm
  apply Weighted.unique S.odd (member.mp L).1 (member.mp R).1
  unfold scale at D
  exact sub_left_inj.mp (mul_right_cancel₀ E ((div_eq_div_iff E E).mp D))

end
end Torus.Duplex.Ridge.Crest
