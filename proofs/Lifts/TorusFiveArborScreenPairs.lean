import TorusFiveArborScreenQuiet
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

theorem avoids (H:Test p a d z) (B:Apart p a d z) (C:Single p a d z):
    Avoid p a d z (quiet p a d z):=by
  intro i X j Y I E S M A
  have V:=pins E ((base p a d z).base X Y M)
  by_cases F:Busy p a d z i
  · rw [Meet,value X F,value Y (exchange V F)] at M
    exact shield H B C X Y I V F M A
  rw [Meet,tied X Y V F,sub_self] at M
  have U:=Int.modEq_zero_iff_dvd.mp M.symm
  rw [show a+1+d=d+1+a by omega] at U
  have K:=remove (exact_at X Y I E) U
  rw [pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at K
  exact A.nz B X K

omit [Fact p.Prime] in
theorem traces (p a d:ℕ) (z:ℕ→ℤ):Trace p a d z (quiet p a d z):=by
  intro i X S M
  refine ⟨i,X,self _ _ _ _ _,?_⟩
  rw [value X (show Busy p a d z i from ⟨S,M⟩)]
  simp

theorem prepared (D:0<d) (H:Test p a d z) (T:Lip p z)
    (B:Apart p a d z) (Q:Small p a d z) (C:Single p a d z):
    Feasible p (a+1) (a+1+(d+1)) (quiet p a d z):=by
  have P:=base p a d z
  apply clear D H P (quiet_lip D T) _ (avoids H B C) ((traces p a d z).across P (across H B))
  intro i X j Y l Z I J K E F S M N
  exact K (Q _ X _ Y _ Z I J (pins E (P.base X Y M)) (pins F (P.base X Z N)))

omit [Fact p.Prime] in
theorem reverse (P:Low p a d z w):Low p a d w z:=fun _ X=>(P _ X).symm

omit [Fact p.Prime] in
theorem slide (P:Low p a d z w) (B:Apart p a d z) (Q:Small p a d z) (C:Single p a d z):
    Apart p a d w ∧ Small p a d w ∧ Single p a d w:=by
  have V:=reverse P
  refine ⟨?_,?_,?_⟩
  · intro i X j Y e E G H
    exact B _ X _ Y e E G ((((P _ Y).sub (P _ X)).of_dvd
      (pow_dvd_pow _ (by omega:e+(d+1)≤a+d))).dvd_iff.mp H)
  · intro i X j Y l Z I J A L
    exact Q _ X _ Y _ Z I J (V.same X Y A) (V.same X Z L)
  intro i X j Y I A S T E F
  exact C _ X _ Y I (V.same X Y A) S T (V.external X E) (V.external X F)

theorem possible (odd:2<p) (D:0<d) (H:Test p a d z) (T:Lip p z)
    (B:Apart p a d z) (Q:Small p a d z) (C:Single p a d z):Possible p a d z:=by
  have F:=prepared D H T B Q C
  have P:=base p a d z
  obtain ⟨B',Q',C'⟩:=slide P B Q C
  have U:=C'.can B'
  exact ⟨_,fun _ X=>(low _ _ _ _ _ X).trans (P _ X),
    U.free Q' F (Switch.lip D F.lip),U.short odd Q' B'⟩

theorem exact_three (D:0<d) (H:Test 3 a d z) (T:Lip 3 z):
    Possible 3 a d z ↔ Apart 3 a d z ∧ Small 3 a d z ∧ Single 3 a d z:=by
  refine ⟨fun K=>⟨(signal K).1,(signal K).2.1,K.single⟩,?_⟩
  exact fun ⟨B,Q,C⟩=>possible (by decide) D H T B Q C

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
