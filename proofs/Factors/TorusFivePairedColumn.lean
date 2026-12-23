import TorusFivePairedLip
import TorusFivePairedCode

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

structure Column (B : Board a p) (z : ZMod p) (b : ℤ) (F : ZMod p → Idx a p)
    : Prop extends Track B z F where
  loc : ∀ i, Agree (a+1) (B.x (F i)) b

theorem Board.column (B : Board a p) (odd : 2<p) (i : Idx a p) :
    ∃ F, Column B (B.Y i) (B.x i) F ∧ F (B.X i)=i := by
  obtain ⟨F,u,on,e⟩ := B.track odd 0 i
  refine ⟨F,⟨u,?_⟩,e i ((B.vertical 0 i i).mpr rfl) rfl⟩
  intro r
  simpa only [zero_mul,sub_zero] using (B.col_eq 0 _ _).mp ((B.vertical 0 _ _).mp (on r))

theorem Column.unique (f : Column B z b F) (g : Column B z c G) (odd : 2<p)
    (e : Agree (a+1) b c) : F=G := by
  funext r
  by_contra n
  apply B.separate odd n ((f.x r).trans (g.x r).symm) ((f.y r).trans (g.y r).symm) 0
  rw [B.col_eq,zero_mul,zero_mul,sub_zero,sub_zero]
  exact ((f.loc r).trans e).trans (g.loc r).symm

theorem Column.lip (f : Column B z b F) (g : Column B z c G) (odd : 2<p)
    (hk : k≤a) (bc : Agree k b c) (r) : Agree (k+1) (B.y (F r)) (B.y (G r)) :=
  B.lip odd ((f.x r).trans (g.x r).symm) ((f.y r).trans (g.y r).symm) (by omega)
    (((down (f.loc r) (by omega)).trans bc).trans (down (g.loc r) (by omega)).symm)

theorem Track.as_column (f : Track B z F) (odd : 2<p) (r : ZMod p) :
    ∃ G, Column B z (B.x (F r)) G ∧ G r=F r := by
  simpa only [f.x,f.y] using B.column odd (F r)

theorem lift_agree {x y t u v : ℤ} (e : Agree (a+1) (x-t*u) (y-t*v)) (le : k≤a+1)
    (diff : (2:ℤ)^k ∣ t*(v-u)) : Agree k x y := by
  have ec := Int.modEq_iff_dvd.mp (down e le)
  apply Int.modEq_iff_dvd.mpr
  convert dvd_add ec diff using 1
  ring

#print axioms Column.lip
end Torus.Paired
