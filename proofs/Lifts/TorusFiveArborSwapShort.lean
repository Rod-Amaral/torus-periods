import TorusFiveArborSwapTrack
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
theorem Small.alone (Q:Small p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y)
    (E:Bundle p a d z x y) (N:¬Twin p a d z x y):change p a d z x=z x:=by
  rcases partner p a d z x with T|⟨U,V⟩
  · rw [changed X,T];simp
  have K:=Q _ X _ U _ Y V.1 I V.bundle E
  exact (N (K ▸ V)).elim

theorem Can.separate (odd:2<p) (C:Can p a d z) (Q:Small p a d z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (E:Exact p a ((y:ℤ)-x)) (T:Twin p a d z x y):
    ¬(p:ℤ)^(a+1+d)∣change p a d z y-change p a d z x:=by
  intro L
  rw [changed X,changed Y,Q.pair X Y T,Q.pair Y X T.symm,tilt_swap x y] at L
  let R:=tilt p a d z x y
  have U:¬(p:ℤ)∣R:=(C.direction X Y T).1
  have W:=(Int.modEq_iff_dvd.mp T.2.2)
  have V:(p:ℤ)^(a+1+d)∣((p:ℤ)^d*(2*R))*((y:ℤ)-x):=by
    convert dvd_add L W using 1
    unfold R
    ring
  rw [show a+1+d=d+1+a by omega] at V
  have K:=remove E V
  rw [pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at K
  rcases (Nat.prime_iff_prime_int.mp (prime p)).dvd_mul.mp K with G|G
  · have D:p∣2:=by exact_mod_cast G
    exact odd.not_ge (Nat.le_of_dvd (by decide) D)
  exact U G

theorem Can.short (odd:2<p) (C:Can p a d z) (Q:Small p a d z) (B:Apart p a d z):
    Short p (a+1) (d+1) (change p a d z):=by
  intro x X y Y e E T D
  have P:=low p a d z
  have K:=(P y Y).sub (P x X)
  by_cases L:e<a
  · exact B _ X _ Y _ L T ((K.of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+d))).dvd_iff.mp D)
  have V:e=a:=by omega
  subst e
  rw [show a+(d+1)=a+1+d by omega] at D
  have I:x≠y:=by rintro rfl;exact T.2 (by simp)
  have G:=K.dvd_iff.mp ((pow_dvd_pow _ (by omega:a+d≤a+1+d)).trans D)
  have A:Bundle p a d z x y:=⟨T.1,Int.modEq_iff_dvd.mpr G⟩
  by_cases W:Twin p a d z x y
  · exact C.separate odd Q X Y T W D
  rw [Q.alone X Y I A W,Q.alone Y X I.symm (show Bundle p a d z y x from
    ⟨A.1.symm,A.2.symm⟩) (fun U=>W U.symm)] at D
  exact W ⟨I,T.1,Int.modEq_iff_dvd.mpr D⟩

theorem Can.block (odd:2<p) (D:0<d) (C:Can p a d z) (Q:Small p a d z)
    (B:Apart p a d z) (H:Feasible p (a+1) (a+1+(d+1)) z):Block p (a+1) (a+1+(d+1)):=
  ⟨_,rfl,_,C.free Q H (lip D H.lip),C.short odd Q B⟩

end Switch

end Torus.Compression.Repair.Prune
