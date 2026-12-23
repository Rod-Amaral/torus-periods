import TorusFiveArborMeanBase
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

theorem fixed_slope (H:Base p a d z) (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (E:Far p (a+1) e (pt p w x) (pt p w y) (pt p w o) W)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  have T:=H _ X _ Y _ Z I J K (P.lower X Y Z L)
  apply along E L
  have A:=E.1
  apply (((P _ Y).sub (P _ X)).of_dvd (pow_dvd_pow _ (by omega:e+d≤a+d))).dvd_iff.mpr
  by_contra G
  apply T
  intro b B Q
  have J₀:=E.2.1
  have B₁:b=e:=by
    rcases lt_trichotomy b e with U|U|U
    · exact (Q.2 ((pow_dvd_pow _ U).trans J₀.1)).elim
    · exact U
    exact (J₀.2 ((pow_dvd_pow _ U).trans Q.1)).elim
  rwa [B₁]

theorem reduce (H:Base p a d z) (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  rcases farOr p (a+1) (pt p w x) (pt p w y) (pt p w o) with ⟨_,_,E⟩|⟨_,_,E⟩|⟨U,_⟩
  · exact fixed_slope H P X Y Z I J K E L
  · obtain ⟨S,A,B⟩:=fixed_slope H P X Z Y J I K.symm E (Repair.swap L)
    exact ⟨S,B,A⟩
  exact (I ((mod_nat.mp U).eq_of_lt_of_lt X Y)).elim

theorem clear (H:Base p a d z) (P:Low p a d z w) (L:Lip p w)
    (U:Local p a d w) (V:Avoid p a d z w) (W:Across p a d w):
    Feasible p (a+1) (a+1+(d+1)) w:=by
  refine ⟨L,?_⟩
  intro x X y Y o Z I J K T
  obtain ⟨S,A,B⟩:=reduce H P X Y Z I J K T
  by_cases E:Same p a x y
  · exact U _ X _ Y _ Z I J K E (V.join P X Y Z I A B E) _ A B
  by_cases G:Same p a x o
  · exact E (V.join P X Z Y J B A G)
  have D₀:¬Same p a y o:=fun R=>E (V.join P Y Z X K (A.swap.next B) A.swap R).symm
  exact W _ X _ Y _ Z E G D₀ _ A B

theorem projected (P:Low p a d z w) (L:Lip p w):
    Feasible p (a+1) (a+1+(d+1)) w ↔
      Base p a d z ∧ Local p a d w ∧ Avoid p a d z w ∧ Fold p a d z w Clear:=by
  constructor
  · intro F
    obtain ⟨U,V,W⟩:=checks P F
    exact ⟨forced P F,U,V,grouped P W⟩
  exact fun ⟨H,U,V,W⟩=>clear H P L U V ((across_iff P).mpr W)

omit [Fact p.Prime] in
theorem tiny (P:Low p a d z w) (Q:Small p a d z):Local p a d w:=by
  intro i X j Y l Z I J K E F S M N
  exact K (Q _ X _ Y _ Z I J (pins E (P.base X Y M)) (pins F (P.base X Z N)))

theorem ternary (P:Low 3 a d z w) (L:Lip 3 w):
    Feasible 3 (a+1) (a+1+(d+1)) w ∧ Short 3 (a+1) (d+1) w ↔
      Base 3 a d z ∧ Screen.Check 3 a d z ∧ Blank 3 a d z w ∧ Avoid 3 a d z w ∧
        Fold 3 a d z w Rules:=by
  constructor
  · rintro ⟨F,K⟩
    have H:Possible 3 a d z:=⟨w,P,F,K⟩
    obtain ⟨_,V,W⟩:=checks P F
    exact ⟨forced P F,⟨(signal H).1,(signal H).2.1,H.single⟩,((blank_iff P).mp K).2,
      V,(centers_iff P).mp W⟩
  rintro ⟨H,⟨B,Q,_⟩,A,V,W⟩
  exact ⟨clear H P L (tiny P Q) V ((centers_iff P).mpr W),(blank_iff P).mpr ⟨B,A⟩⟩

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
