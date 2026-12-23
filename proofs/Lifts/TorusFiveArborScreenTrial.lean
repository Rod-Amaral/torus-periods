import TorusFiveArborScreenSample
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

namespace Trial
open Torus.Compression.Pivot.Rows.Sample
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000

theorem line_mod (A:Meet 3 6 7 root S x y):(3:ℤ)^6∣root y-root x:=
  (Int.ModEq.of_dvd (pow_dvd_pow _ (by decide:6≤7)) A).dvd_iff.mpr
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem calm (X:x<9):¬Busy 3 1 6 root x:=by
  rintro ⟨S,j,Y,l,Z,I,J,K,M,N⟩
  have B:∀x y l:Fin 9,¬(3:ℤ)∣(y.val:ℤ)-x.val → ¬(3:ℤ)∣(l.val:ℤ)-x.val →
      ¬(3:ℤ)∣(l.val:ℤ)-y.val → (3:ℤ)^6∣root y.val-root x.val →
      ¬(3:ℤ)^6∣root l.val-root x.val:=by decide +kernel
  exact B ⟨_,X⟩ ⟨_,Y⟩ ⟨_,Z⟩ I J K (line_mod M) (line_mod N)

theorem slope (X:x<9) (A:Outer 3 1 6 root x S):S≡1 [ZMOD (3:ℤ)]:=by
  obtain ⟨y,Y,N,F⟩:=A
  have B:∀x y:Fin 9,¬(3:ℤ)∣(y.val:ℤ)-x.val → (3:ℤ)^6∣root y.val-root x.val →
      root y.val-root x.val≡(3:ℤ)^6*1*((y.val:ℤ)-x.val) [ZMOD (3:ℤ)^7]:=by decide +kernel
  have H:=Int.modEq_iff_dvd.mp (Int.ModEq.trans (Int.ModEq.symm F)
    (B ⟨_,X⟩ ⟨_,Y⟩ N (line_mod F)))
  dsimp only at H
  have G:(3:ℤ)^7∣3^6*((1-S)*((y:ℤ)-x)):=by
    convert H using 1
    norm_num
    ring
  rw [show (3:ℤ)^7=3^6*3 by norm_num,Int.mul_dvd_mul_iff_left (by norm_num:(3:ℤ)^6≠0)] at G
  exact Int.modEq_iff_dvd.mpr (((Nat.prime_iff_prime_int.mp (by decide:Nat.Prime 3)).dvd_mul.mp G).resolve_right N)

theorem correct:Check 3 1 6 root:=by
  refine ⟨?_,?_,?_⟩
  · intro i X j Y e E G
    have B:∀x y:Fin 9,¬(3:ℤ)∣(y.val:ℤ)-x.val →
      ¬(3:ℤ)^7∣root y.val-root x.val:=by decide +kernel
    rw [show e=0 by omega]
    exact B ⟨_,X⟩ ⟨_,Y⟩ (by rw [show e=0 by omega] at G;exact G.2)
  · intro i X j Y l Z I J M N
    have B:∀x y l:Fin 9,x≠y → x≠l → (3:ℤ)∣(y.val:ℤ)-x.val →
      (3:ℤ)∣(l.val:ℤ)-x.val → root x.val≡root y.val [ZMOD (3:ℤ)^7] →
      root x.val≡root l.val [ZMOD (3:ℤ)^7] → y.val=l.val:=by decide +kernel
    exact B ⟨_,X⟩ ⟨_,Y⟩ ⟨_,Z⟩ (fun L=>I (congrArg Fin.val L)) (fun L=>J (congrArg Fin.val L))
      M.1 N.1 M.2 N.2
  intro i X j Y I V S T U W
  exact (slope X U).trans (slope X W).symm

theorem voted (X:x<9):Votes 3 2 1 5 table x (root x):=by
  have B:∀i:Fin 9,3<2*Torus.Compression.Pivot.Majority.Rays.Local.count 3 2 1 5 table i.val (root i.val):=by decide +kernel
  exact B ⟨_,X⟩

theorem passes:Pass 3 1 1 6 table:=by
  apply (canonical (by decide:0<6)).mpr
  refine ⟨root,?_,correct⟩
  intro i X
  rw [demand,ite_eq_right (calm X)]
  exact voted X

end Trial

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
