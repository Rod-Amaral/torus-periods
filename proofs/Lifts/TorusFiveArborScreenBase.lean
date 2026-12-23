import TorusFiveArborViewBoard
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

def Busy (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=∃S,Active p a d z x S

noncomputable def demand (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  if Busy p a d z x then d else d-1

abbrev Test (p a d:ℕ) (z:ℕ→ℤ) := Obstruction p (a+1) z (demand p a d z)

omit [Fact p.Prime] in
theorem baseline (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):d-1≤demand p a d z x:=by
  unfold demand
  split <;>omega

omit [Fact p.Prime] in
theorem top (V:Busy p a d z x):d≤demand p a d z x:=by
  simp [demand,V]

omit [Fact p.Prime] in
theorem close_level (D:0<d) (H:Test p a d z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (L:Line (p^(a+1)) (p^(a+1+d)) (pt p z x) (pt p z y) (pt p z o)):
    ¬Fast p (a+1) d z x y:=by
  have E:d-1+1=d:=by omega
  have F:=H _ X _ Y _ Z I J K _ (baseline _ _ _ _ _) (baseline _ _ _ _ _)
    (baseline _ _ _ _ _) (by rwa [E])
  rw [E] at F
  exact F.1

theorem fixed_slope (D:0<d) (H:Test p a d z) (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (E:Far p (a+1) e (pt p w x) (pt p w y) (pt p w o) W)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  have T:=close_level D H X Y Z I J K (P.lower X Y Z L)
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

theorem reduce (D:0<d) (H:Test p a d z) (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (L:Line (p^(a+1)) (p^(a+1+(d+1))) (pt p w x) (pt p w y) (pt p w o)):
    ∃S,Meet p d (a+1+d) w S x y ∧ Meet p d (a+1+d) w S x o:=by
  rcases farOr p (a+1) (pt p w x) (pt p w y) (pt p w o) with ⟨_,_,E⟩|⟨_,_,E⟩|⟨U,_⟩
  · exact fixed_slope D H P X Y Z I J K E L
  · obtain ⟨S,A,B⟩:=fixed_slope D H P X Z Y J I K.symm E (Repair.swap L)
    exact ⟨S,B,A⟩
  exact (I ((mod_nat.mp U).eq_of_lt_of_lt X Y)).elim

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
