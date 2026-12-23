import TorusFiveArborMeanPeriod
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

namespace Example
open Torus.Compression.Pivot.Rows.Sample
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000

def table (i:ℕ):ℤ:=
  match i%27 with
  | 0=>729
  | 1=>1458
  | 2=>6561
  | 3=>0
  | 4=>237
  | 5=>9
  | 6=>384
  | 7=>117
  | 8=>723
  | 9=>2187
  | 10=>5103
  | 11=>10206
  | 12=>2187
  | 13=>2424
  | 14=>2196
  | 15=>2571
  | 16=>2304
  | 17=>2910
  | 18=>0
  | 19=>7290
  | 20=>1458
  | 21=>729
  | 22=>966
  | 23=>738
  | 24=>1113
  | 25=>846
  | _=>1452

def root (i:ℕ):ℤ:=
  match i%9 with
  | 0=>0
  | 1=>729
  | 2=>1458
  | 3=>0
  | 4=>237
  | 5=>9
  | 6=>384
  | 7=>117
  | _=>723

theorem finite :
    ∀x y l:Fin 27,x<y → y<l →
    test 27 177147 ((y.val:ℤ)-x.val) (3*table y.val-3*table x.val)
      ((l.val:ℤ)-x.val) (3*table l.val-3*table x.val):=by
  unfold Torus.Compression.Pivot.Rows.Sample.test
  decide +kernel

theorem compatible :Lip 3 table:=by
  intro j u v A
  by_cases K:3≤j
  · have H:u%27=v%27:=mod_nat.mp ((pow_dvd_pow _ K).trans A)
    simp [table,H]
  have F:∀x y:Fin 27,∀b:Fin 3,(3:ℤ)^b.val∣(y.val:ℤ)-x.val →
      (3:ℤ)^b.val∣table y.val-table x.val:=by decide +kernel
  have B (x:ℕ):(x:ℤ)≡↑(x%27) [ZMOD (3:ℤ)^j]:=by
    apply Int.ModEq.of_dvd (pow_dvd_pow 3 (by omega:j≤3))
    exact_mod_cast (Nat.mod_modEq x 27).symm
  have G:=F ⟨u%27,Nat.mod_lt _ (by decide)⟩ ⟨v%27,Nat.mod_lt _ (by decide)⟩
    ⟨j,by omega⟩ (((B v).sub (B u)).dvd_iff.mp A)
  change (3:ℤ)^j∣table v-table u
  simpa only [table,Nat.mod_mod] using G

theorem increasing (X:x<27) (Y:y<27) (Z:o<27) (I:x<y) (J:y<o):
    ¬Line (3^3) (3^11) (pt 3 table x) (pt 3 table y) (pt 3 table o):=
  fun H=>excludes (finite ⟨x,X⟩ ⟨y,Y⟩ ⟨o,Z⟩ I J) (determinant H)

theorem feasible :Feasible 3 3 11 table:=by
  refine ⟨compatible,?_⟩
  intro i X j Y l Z I J K L
  by_cases F:i<j
  · by_cases T:j<l
    · exact increasing X Y Z F T L
    by_cases U:i<l
    · exact increasing X Z Y U (by omega) (Repair.swap L)
    exact increasing Z X Y (by omega) F (rotateLine (rotateLine L))
  by_cases G:i<l
  · exact increasing Y X Z (by omega) G (rotateLine (rotateLine (Repair.swap L)))
  by_cases W:j<l
  · exact increasing Y Z X W (by omega) (rotateLine L)
  exact increasing Z Y X (by omega) (by omega) (rotateLine (Repair.swap L))


end Example

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
