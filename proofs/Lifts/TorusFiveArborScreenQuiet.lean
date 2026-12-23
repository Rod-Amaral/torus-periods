import TorusFiveArborScreenCross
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
theorem exchange (V:Bundle p a d z x y) (B:Busy p a d z x):Busy p a d z y:=by
  obtain ⟨S,A⟩:=B
  exact ⟨S,Digit.active V.reverse A⟩

theorem shield (H:Test p a d z) (B:Apart p a d z) (C:Single p a d z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y) (V:Bundle p a d z x y)
    (A:Busy p a d z x) (M:Meet p d (a+1+d) z S x y) (U:Outer p a d z x S):False:=by
  obtain ⟨T,F⟩:=A
  have E:=C _ X _ Y I V T S F.outer U
  have G:=exchange V ⟨T,F⟩
  have F₀:=F
  obtain ⟨l,L,o,O,J,K,N,R,W⟩:=F
  obtain ⟨e,A₀,E₀⟩:=order_below J
  obtain ⟨R₀,P,Q⟩:=R.extend E₀ A₀
  have D:Busy p a d z l:=⟨T,_,O,_,X,N,mt Same.symm J,mt Same.symm K,R.swap.next W,R.swap⟩
  exact occupied H B X L Y J I (fun T₀=>J (T₀.symm ▸ V.1))
    ⟨T,F₀⟩ D G P (M.replace V.1 (Q.trans E).symm)

noncomputable def quiet (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=
  let i:=x%p^(a+1)
  if Busy p a d z i then z i else z i % (p:ℤ)^(a+d)

omit [Fact p.Prime] in
theorem value (X:x<p^(a+1)) (A:Busy p a d z x):quiet p a d z x=z x:=by
  simp [quiet,Nat.mod_eq_of_lt X,A]

omit [Fact p.Prime] in
theorem base (p a d:ℕ) (z:ℕ→ℤ):Low p a d z (quiet p a d z):=by
  intro x X
  simp only [quiet,Nat.mod_eq_of_lt X]
  split
  · exact Int.ModEq.refl _
  exact Int.mod_modEq _ _

omit [Fact p.Prime] in
theorem tied (X:x<p^(a+1)) (Y:y<p^(a+1)) (V:Bundle p a d z x y)
    (A:¬Busy p a d z x):quiet p a d z y=quiet p a d z x:=by
  have U:¬Busy p a d z y:=fun S=>A (exchange V.reverse S)
  simp only [quiet,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt Y,A,U,↓reduceIte]
  exact V.2.symm

theorem quiet_lip (D:0<d) (H:Lip p z):Lip p (quiet p a d z):=by
  have P:Preserve p (a+1) z (quiet p a d z) (fun _=>d-1):=by
    intro i X
    rw [show a+1+(d-1)=a+d by omega]
    exact base p a d z _ X
  apply Prune.lip (k:=0) P H (fun i X=>⟨i,X,Nat.ModEq.refl _,rfl⟩)
  intro i
  simp only [quiet,Nat.mod_mod]

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
