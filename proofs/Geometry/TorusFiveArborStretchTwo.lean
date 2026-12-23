import TorusFiveArborStretchSpan
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

omit [Fact p.Prime] in
theorem distinct (N:x≠y):¬(p:ℤ)^a∣(y.val:ℤ)-x.val:=
  fun T=>N (Fin.ext ((mod_nat.mp T).eq_of_lt_of_lt x.isLt y.isLt))

omit [Fact p.Prime] in
theorem position (N:x≠y) (P:(p:ℤ)^(a-1)∣(y.val:ℤ)-x.val):
    Exact p (a-1) ((y.val:ℤ)-x.val):=
  ⟨P,fun H=>distinct N ((pow_dvd_pow _ (show a≤a-1+1 by omega)).trans H)⟩

def Neighbors (p a d:ℕ) (z:ℕ→ℤ) (x y:Fin (p^a)):Prop:=
  (p:ℤ)^(a-1)∣(y.val:ℤ)-x.val ∧ (p:ℤ)^(a+d)∣z y.val-z x.val

theorem weak (odd:2<p) (H:Feasible p (a+1) n z)
    (Q:Common p a d z) (R:Apart p a d z)
    (N:¬FixedClass p a (a+(d+1)) z x.val)
    (J:e<a) (E:Exact p e ((y.val:ℤ)-x.val))
    (G:(p:ℤ)^(e+d)∣z y.val-z x.val):Neighbors p a d z x y:=by
  have K:=exposed odd H x.isLt (Q _ x.isLt) N
  have B:(p:ℤ)^(e+d+1)∣z y.val-z x.val:=Classical.byContradiction fun U=>
    K y.val (y.isLt.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_succ a)))
      _ J E ⟨G,U⟩
  have V:a-1≤e:=le_of_not_gt fun T=>R _ x.isLt _ y.isLt e T E B
  exact ⟨(pow_dvd_pow _ V).trans E.1,(pow_dvd_pow _ (by omega:a+d≤e+d+1)).trans B⟩

theorem two (odd:2<p) (H:Feasible p (a+1) n z)
    (Q:Common p a d z) (R:Apart p a d z)
    (N:¬FixedClass p a (a+(d+1)) z x.val) (ij:x≠y) (il:x≠o) (jl:y≠o)
    (L:Line (p^a) (p^(a+d)) (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o))
    (E:Far p a e (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o) W):
    Neighbors p a d z x y ∧ Neighbors p a d z x o:=by
  have V:=span H (Q _ x.isLt) (Q _ y.isLt) (Q _ o.isLt) ij il jl L E
  have T:=weak (x:=x) (y:=y) odd H Q R N E.1 E.2.1 V
  have P:(p:ℤ)^(a-1)∣(o.val:ℤ)-x.val:=
    (E.2.2.of_dvd (pow_dvd_pow _ (Nat.sub_le a 1))).dvd_iff.mpr (dvd_mul_of_dvd_right T.1 W)
  have U:=position il P
  obtain ⟨v,B⟩:=ratio U T.1 a
  have A:a-1<a:=by have:=E.1;omega
  have M:=span H (Q _ x.isLt) (Q _ o.isLt) (Q _ y.isLt) il ij jl.symm (swap L)
    (W:=v) (e:=a-1) ⟨A,U,B⟩
  exact ⟨T,weak odd H Q R N A U M⟩

#print axioms two

end Stretch

end Column

end Repair

end Torus.Compression
