import TorusFiveArborWaveMicro
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

theorem envelope (T:Tint 3 3 2 z f) (J:f 0=0)
    (D:∀x<27,f x=u→(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤n):
    Window.On (pad z) (credit C) (b+2) (addDigit (centre z) 3 u) 4 (81+3*n):=by
  intro x X W
  have K:(x:F)=0:=by
    have H:centre z≡pad z x [ZMOD (3:ℤ)^(3+2)]:=(keep (centre z) 3 u).trans
      (W.symm.of_dvd (pow_dvd_pow _ (by decide)))
    have V:=pad_same (Int.modEq_iff_dvd.mp H)
    rw [put_cast] at V
    exact V
  have F₁:f (x/3)=u:=by
    have R:pad z (put (0:F) (x/3))≡addDigit (centre z) 3 u [ZMOD (3:ℤ)^6]:=by
      conv_lhs=>rw [←K,put_self]
      exact W
    obtain ⟨i,y,Y,M⟩:=breakdown (p:=3) (a:=2) (show x/3<3^3 by omega)
    obtain ⟨l,w,H,E⟩:=breakdown Y
    let v:F:=w
    have A:v.val=w:=by rw [show v=(w:F) from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (show w<3 from H)]
    rw [M,E,←A] at R ⊢
    apply (member (d:=1) T J i l v u).mp
    exact mem_filter.mpr ⟨mem_univ _,R⟩
  have U:=D _ (by omega:x/3<27) F₁
  rw [Globe.signs] at U ⊢
  rw [show b+2+1=b+1+1+1 by omega,sum_range_succ',sum_range_succ']
  simp only [Globe.credit,ite_true,ite_eq_right (by decide:(2:F)≠1),←mul_add,←mul_sum]
  omega

theorem large_five (L:Large k) (U:x≤1) (V:y≤1):ask k x y=7:=by
  rcases L with rfl|rfl|rfl <;> interval_cases x <;> interval_cases y <;> decide

theorem due (G:Micro b z C) (T:Tint 3 3 2 z f) (J:f 0=0) (A:5≤points (panel z C 1 i u))
    (D:∀x<27,f x=u→(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤n):
    61+beam (loadMap (panel z C 1)) i u 0≤n:=by
  obtain ⟨_,X,Y⟩:=low G.height G.valid G.alive G.level
  have E:=padding G.height.lip G.valid
  have B:=G.level
  have K:=Window.track_point (i:=i) (d:=3) (h:=0) (u:=u) (p:=centre z) E (by omega)
    (lt_of_lt_of_le (by decide:0<5) A) (envelope T J D)
  rw [Window.pay_next,Window.pay_next,prepaid E X Y,
    caps E (by omega:1≤b) one_ne_zero,caps E (by omega:1≤b) (by decide:(2:F)≠0),
    caps E (by omega:2≤b) one_ne_zero,caps E (by omega:2≤b) (by decide:(2:F)≠0),far_zero,
    quota E (by omega:2≤b) one_ne_zero,quota E (by omega:2≤b) (by decide:(2:F)≠0),
    G.six.1,G.six.2,G.five.1,G.five.2] at K
  have L:Large (panel z C 1 i u):=by
    obtain ⟨a,F₁⟩:=G.row i
    rw [F₁] at A ⊢
    exact (properties _).2.1 u A
  have Q:roomFor (panel z C 1) 5 5 i u=7:=by
    unfold roomFor slack
    exact large_five L (by omega) (by omega)
  unfold Globe.panel at Q ⊢
  rw [Q] at K
  norm_num only
  omega

end Torus.Pencil.Arbor.Depth.Wave
