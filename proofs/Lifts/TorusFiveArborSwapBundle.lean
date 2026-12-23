import TorusFiveArborSwapAffine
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

def Same (p a:ℕ) (x y:ℕ):Prop:=(p:ℤ)^a∣(y:ℤ)-x
def Bundle (p a d:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop:=
  Same p a x y ∧ z x≡z y [ZMOD (p:ℤ)^(a+d)]
def Twin (p a d:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop:=
  x≠y ∧ Same p a x y ∧ z x≡z y [ZMOD (p:ℤ)^(a+1+d)]
def Small (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),∀o<p^(a+1),x≠y → x≠o →
    Bundle p a d z x y → Bundle p a d z x o → y=o
def Outer (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (S:ℤ):Prop:=
  ∃y<p^(a+1),¬Same p a x y ∧ Meet p d (a+d) z S x y
def Locks (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (R:ℤ):Prop:=
  ∀S:ℤ,Outer p a d z x S → S≡R [ZMOD (p:ℤ)]

def OpenPair (p a d:ℕ) (z:ℕ→ℤ) (x y:ℕ) (R:ℤ):Prop:=
  ¬(p:ℤ)∣R ∧ Locks p a d z x R ∧ Locks p a d z y R

def Can (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),Twin p a d z x y → ∃R,OpenPair p a d z x y R

def Apart (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),Fast p a (d+1) z x y

omit [Fact p.Prime] in
theorem Same.symm (E:Same p a x y):Same p a y x:=by
  rw [Same,←neg_sub]
  exact dvd_neg.mpr E

omit [Fact p.Prime] in
theorem Same.next (E:Same p a x y) (F:Same p a y o):Same p a x o:=by
  rw [Same,←sub_add_sub_cancel (o:ℤ) (y:ℤ) (x:ℤ)]
  exact dvd_add F E

omit [Fact p.Prime] in
theorem Twin.symm (E:Twin p a d z x y):Twin p a d z y x:=
  ⟨E.1.symm,E.2.1.symm,E.2.2.symm⟩

omit [Fact p.Prime] in
theorem Twin.bundle (E:Twin p a d z x y):Bundle p a d z x y:=
  ⟨E.2.1,E.2.2.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+1+d))⟩

omit [Fact p.Prime] in
theorem Bundle.meet (E:Bundle p a d z x y) (S:ℤ):Meet p d (a+d) z S x y:=by
  rw [Meet]
  apply Int.ModEq.trans (Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp E.2))
  apply Int.ModEq.symm
  rw [Int.modEq_zero_iff_dvd,pow_add,mul_comm _ ((y:ℤ)-x)]
  exact mul_dvd_mul E.1 (dvd_mul_right _ _)

omit [Fact p.Prime] in
theorem Bundle.transfer (E:Bundle p a d z x y) (M:Outer p a d z y S):Outer p a d z x S:=by
  obtain ⟨o,O,N,V⟩:=M
  exact ⟨o,O,fun T=>N (E.1.symm.next T),(E.meet S).next V⟩

omit [Fact p.Prime] in
theorem Low.base (P:Low p a d z w) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (M:Meet p d (a+1+d) w S x y):Meet p d (a+d) z S x y:=
  ((P _ Y).sub (P _ X)).symm.trans (Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+1+d)) M)

omit [Fact p.Prime] in
theorem pins (E:Same p a x y) (M:Meet p d (a+d) z S x y):Bundle p a d z x y:=by
  refine ⟨E,Int.modEq_iff_dvd.mpr (Int.ModEq.dvd_iff M |>.mpr ?_)⟩
  rw [pow_add,mul_comm _ ((y:ℤ)-x)]
  exact mul_dvd_mul E (dvd_mul_right _ _)

omit [Fact p.Prime] in
theorem outside (P:Low p a d z w) (Q:Small p a d z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y) (J:x≠o) (K:y≠o)
    (M:Meet p d (a+1+d) w S x y) (N:Meet p d (a+1+d) w S x o):
    Outer p a d z x S:=by
  have B:=P.base X Y M
  have C:=P.base X Z N
  by_cases E:Same p a x y
  · exact ⟨o,Z,fun G=>K (Q _ X _ Y _ Z I J (pins E B) (pins G C)),C⟩
  exact ⟨y,Y,E,B⟩

end Switch

end Torus.Compression.Repair.Prune
