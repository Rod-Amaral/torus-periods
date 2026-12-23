import TorusFiveArborSwapThird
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

omit [Fact p.Prime] in
theorem Low.external (P:Low p a d z w) (X:x<p^(a+1)) (A:Outer p a d z x S):
    Outer p a d w x S:=by
  obtain ⟨y,Y,N,M⟩:=A
  exact ⟨y,Y,N,((P _ Y).sub (P _ X)).trans M⟩

omit [Fact p.Prime] in
theorem Outer.nz (A:Outer p a d z x S) (B:Apart p a d z) (X:x<p^(a+1)):¬(p:ℤ)∣S:=by
  obtain ⟨y,Y,N,M⟩:=A
  obtain ⟨e,E,T⟩:=order_below N
  intro U
  apply B _ X _ Y _ E T
  apply (Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+d)) M).dvd_iff.mpr
  rw [pow_add,mul_comm _ ((y:ℤ)-x),pow_succ]
  exact mul_dvd_mul T.1 (mul_dvd_mul_left _ U)

theorem lock (P:Low 3 a d z w)
    (H:Feasible 3 (a+1) (a+1+(d+1)) w) (T:Short 3 (a+1) (d+1) w)
    (X:x<3^(a+1)) (Y:y<3^(a+1)) (I:x≠y) (V:Bundle 3 a d z x y):
    ∃R,OpenPair 3 a d z x y R:=by
  have E:=exact_at X Y I V.1
  obtain ⟨R,M⟩:=solve E (Int.modEq_iff_dvd.mp (P.same X Y V).2) (a+1+d)
  have N:=M.nz X Y T E (Nat.lt_succ_self _)
  have A:Locks 3 a d z x (-R):=by
    intro S U
    have B:=excluded H X Y I V.1 M (P.external X U)
    have D:¬(3:ℤ)∣S-R:=fun G=>B (Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr G))
    exact opposite N (U.nz (P.apart T) X) D
  exact ⟨-R,mt dvd_neg.mp N,A,fun _ U=>A _ (V.transfer U)⟩

def Possible (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∃w,Low p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧ Short p (a+1) (d+1) w

theorem signal (K:Possible 3 a d z):
    Apart 3 a d z ∧ Small 3 a d z ∧ Can 3 a d z:=by
  obtain ⟨w,P,H,T⟩:=K
  refine ⟨P.apart T,?_,?_⟩
  · intro i X j Y l Z I J M N
    exact no_three T H _ X _ Y _ Z I J (P.same X Y M) (P.same X Z N)
  intro x X y Y V
  exact lock P H T X Y V.1 V.bundle

theorem classify (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z):
    Possible 3 a d z ↔ Apart 3 a d z ∧ Small 3 a d z ∧ Can 3 a d z:=by
  refine ⟨signal,?_⟩
  rintro ⟨B,Q,C⟩
  exact ⟨_,low _ _ _ _,C.free Q H (lip D H.lip),C.short (by decide) Q B⟩

theorem repair243 (H:Feasible 3 5 12 z) (B:Apart 3 4 6 z)
    (Q:Small 3 4 6 z) (C:Can 3 4 6 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  have K:=C.block (by decide) (by decide) Q B H
  obtain ⟨_,V,_,T⟩:=(block_iff (d:=6)).mp K
  exact shorter729 V T

end Switch

end Torus.Compression.Repair.Prune
