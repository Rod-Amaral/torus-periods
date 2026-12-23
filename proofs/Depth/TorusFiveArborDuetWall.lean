import TorusFiveArborDuetSides
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem must_match (H:Feasible 3 (a+t+2) n z)
    (Q:n≤heightIndex 3 (a+1)+D+(t+1))
    (X:x<3^(a+t+2)) (Y:y<3^(a+t+2)) (Z:DeepAt 3 (t+1) (a+t+2) D z x)
    (K:Exact 3 0 ((y:ℤ)-x)) (P:(3:ℤ)^D∣z y-z x):
    Related D z x y:=by
  let r:=x%3^(t+1)
  have R:r<3^(t+1):=Nat.mod_lt _ (Nat.pow_pos (by decide))
  have G:r≡x [MOD 3^(t+1)]:=same_residue _
  rw [show a+t+2=t+1+(a+1) by omega] at H X Y Z
  have E:starts 3 (t+1) (a+1) D z r:=by
    constructor
    · exact fun u U W=>Z u U (G.symm.trans W)
    intro L
    have :=L.toll (by decide) (by omega:0<a+1) H R
    omega
  have C:=(E.wall (by decide) H R).2
  rw [show t+1+(a+1)=a+(t+1)+1 by omega] at Y
  have J:(3:ℤ)^(0+1)∣(x:ℤ)-r:=by
    apply (pow_dvd_pow _ (show 0+1≤t+1 by omega)).trans
    have P₁:=Nat.modEq_iff_dvd.mp G
    rw [Nat.cast_pow] at P₁
    exact P₁
  by_contra W
  apply C _ Y 0 (by omega) (exact_replace K J)
  apply exact_replace (u:=z x)
  · rw [zero_add]
    exact ⟨P,W⟩
  exact (pow_dvd_pow _ (show 0+D+1≤t+1+D by omega)).trans (E.compare X)

theorem Scene.continue_prefix (S:Scene a (t+1) D (n+1) z f A B)
    (Q:n+1≤heightIndex 3 (a+1)+D+(t+1+1))
    (W:Both (a+t+2) f A B) (M:7*high (a+t+3) (t+1) D z<groupSize 3 (a+t+3) f A)
    (P:PartialPrefix 3 (a+t+3) D z f B) (i:F):
    PartialPrefix 3 (a+t+2) D (child z i) (f ∘ put i) B:=by
  obtain ⟨l,L,u,U,C,H⟩:=S.sides W M i
  have V (y) (Y:y<3^(a+t+2)) (K:f (put i y)=B):Related D z (put l u) (put i y):=by
    have G:=put_lt l U
    have J:=put_lt i Y
    apply must_match (t:=t+1) S.proof.good Q G J ((at_child S.proof.good.lip l).mpr H)
    · rw [Exact,pow_zero,pow_one]
      refine ⟨one_dvd _,?_⟩
      intro N
      have R:(put l u:F)=(put i y:F):=(ZMod.natCast_eq_natCast_iff _ _ 3).mpr
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr N))
      rw [put_cast,put_cast] at R
      exact L R
    exact P _ G C _ J K
  intro x X R y Y K
  have Z:=V x X R
  have T:=V y Y K
  unfold Related at Z T
  have F₁:=dvd_sub T Z
  rw [sub_sub_sub_cancel_right,dy S.proof.good.lip,pow_succ'] at F₁
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp F₁
end Torus.Pencil.Arbor.Depth.Duet
