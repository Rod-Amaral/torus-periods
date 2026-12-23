import TorusFiveArborScreenBase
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

namespace Screen
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {u₀ v₀:ℕ→ℤ} {c:ℕ→ℕ}

omit [Fact p.Prime] in
theorem external_fast (B:Apart p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (I:¬Same p a x y):Fast p (a+1) (d+1) z x y:=by
  intro j _ E
  exact B _ X _ Y j (lt_of_not_ge (fun K=>I ((pow_dvd_pow _ K).trans E.1))) E

omit [Fact p.Prime] in
theorem occupied (H:Test p a d z) (B:Apart p a d z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1))
    (I:¬Same p a x y) (J:x≠o) (K:y≠o)
    (A:Busy p a d z x) (F:Busy p a d z y) (G:Busy p a d z o)
    (M:Meet p d (a+1+d) z S x y) (N:Meet p d (a+1+d) z S x o):False:=
  (H _ X _ Y _ Z (different I) J K d (top A) (top F) (top G) (M.line N)).1
    (external_fast B X Y I)

omit [Fact p.Prime] in
theorem across (H:Test p a d z) (B:Apart p a d z):Across p a d z:=by
  intro x X y Y o Z I J K S M N
  have P:Low p a d z z:=fun _ _=>Int.ModEq.refl _
  have A:=P.base X Y M
  have V:=P.base X Z N
  have G:=A.swap.next V
  exact occupied H B X Y Z I (different J) (different K)
    ⟨S,_,Y,_,Z,I,J,K,A,V⟩ ⟨S,_,Z,_,X,K,mt Same.symm I,mt Same.symm J,G,A.swap⟩
    ⟨S,_,X,_,Y,mt Same.symm J,mt Same.symm K,I,V.swap,G.swap⟩ M N

theorem clear (D:0<d) (H:Test p a d z) (P:Low p a d z w) (L:Lip p w)
    (U:Local p a d w) (V:Avoid p a d z w) (W:Across p a d w):
    Feasible p (a+1) (a+1+(d+1)) w:=by
  refine ⟨L,?_⟩
  intro x X y Y o Z I J K T
  obtain ⟨S,A,B⟩:=reduce D H P X Y Z I J K T
  by_cases E:Same p a x y
  · exact U _ X _ Y _ Z I J K E (V.join P X Y Z I A B E) _ A B
  by_cases G:Same p a x o
  · exact E (V.join P X Z Y J B A G)
  have D₀:¬Same p a y o:=fun R=>E (V.join P Y Z X K (A.swap.next B) A.swap R).symm
  exact W _ X _ Y _ Z E G D₀ _ A B

theorem criterion (D:0<d) (H:Test p a d z) (T:Lip p z):
    (∃w,Low p a d z w ∧ Trace p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
      Short p (a+1) (d+1) w) ↔ Apart p a d z ∧ Ready p a d z:=by
  constructor
  · rintro ⟨w,P,C,F,K⟩
    obtain ⟨A,B⟩:=(blank_iff P).mp K
    obtain ⟨U,V,_⟩:=checks P F
    have J:=jobs_iff.mpr ⟨P,C,B,V,U⟩
    exact ⟨A,fun _ _=>⟨w,fun _ X _=>J _ X⟩⟩
  rintro ⟨A,R⟩
  obtain ⟨P,C,B,V,U⟩:=jobs_iff.mp R.jobs
  exact ⟨_,P,C,clear D H P (R.lip D T) U V (C.across P (across H A)),
    (blank_iff P).mpr ⟨A,B⟩⟩

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
