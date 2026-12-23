import TorusFiveArborLensTwins
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem correction (R:(q:F)≠0) (Y Z:ℤ) (e d:ℕ)
    (M:fits 3 e d q Y Z):
    ∃b:ℤ,fits 3 (e+1) d q (Y+3^e*b) Z:=by
  obtain ⟨w,W⟩:=Int.modEq_iff_dvd.mp (Int.ModEq.symm M)
  let b:=((w:F)/q).val
  have K:(↑(3:ℕ):ℤ)∣(q:ℤ)*b-w:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp only [b,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ R]
  refine ⟨b,?_⟩
  rw [fits,Int.modEq_iff_dvd,show e+1+d=e+d+1 by omega,pow_succ]
  convert mul_dvd_mul_left ((↑(3:ℕ):ℤ)^(e+d)) K using 1
  simp only [pow_add,Nat.cast_ofNat] at W ⊢
  linear_combination -W

theorem advance (L:Lip 3 z) (S:Woven k A B t f)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A)
    (R:(q:F)≠0) (H:d<D) (P:0<e) (J:e<t)
    (Y:y<3^(k+t+1)) (E:f y=A) (N:¬(3:ℤ)∣(y:ℤ)-x)
    (M:fits 3 e d q ((y:ℤ)-x) (z y-z x)):
    ∃v<3^(k+t+1),f v=A ∧ ¬(3:ℤ)∣(v:ℤ)-x ∧ fits 3 (e+1) d q ((v:ℤ)-x) (z v-z x):=by
  obtain ⟨b,K⟩:=correction R _ _ _ _ M
  obtain ⟨v,V,C,U⟩:=S.reach ((y:ℤ)+3^e*b)
  have I:(3:ℤ)^(e+1)∣(v:ℤ)-(y+3^e*b):=(pow_dvd_pow _ J).trans U
  have T:(3:ℤ)^e∣(v:ℤ)-y:=by
    rw [←sub_sub] at I
    exact (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (Nat.le_succ e)).trans I)
  have A₁:=row_gain L G Y V E C P (by omega) T
  have W:(↑(3:ℕ):ℤ)^(e+1+d)∣z v-z y:=(pow_dvd_pow _ (by omega:e+1+d≤e+D)).trans A₁
  refine ⟨v,V,C,fun Q=>N ?_,?_⟩
  · have :=dvd_sub Q ((dvd_pow_self _ P.ne').trans T)
    rwa [sub_sub_sub_cancel_left] at this
  have Z:z y≡z v [ZMOD (↑(3:ℕ):ℤ)^(e+1+d)]:=Int.modEq_iff_dvd.mpr W
  apply ((Z.symm.sub_right _).trans K).trans
  rw [Int.modEq_iff_dvd,←mul_sub,add_comm (e+1) d,pow_add,mul_assoc]
  rw [show (v:ℤ)-x-(y-x+3^e*b)=v-(y+3^e*b) by ring]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right I _)
end Torus.Pencil.Arbor.Depth.Lens
