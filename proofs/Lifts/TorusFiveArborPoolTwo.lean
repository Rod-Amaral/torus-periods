import TorusFiveArborPoolSharp
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

namespace Profile
open Torus.Compression.Sums
variable {x y u v:ℕ}

theorem single (S:Finset ι) (cols:ι→ℤ):
    need p 1 S cols=Sums.units p 1 S.card:=by
  simp only [need,total,Sums.units,pow_one]

theorem two (S:Finset ι) (cols:ι→ℤ):
    need p 2 S cols≤1 ↔ ∑i:ZMod p,Sums.units p 1 (child p S cols i).card≤p:=by
  rw [need,ceil_iff,one_mul]
  simp only [single]

theorem full (Q:p^k*n=S.card):
    need p k S cols≤n ↔ ∀r d,r+d=k → level p r d S cols=S.card:=by
  have P:=(Fact.out:p.Prime).pos
  rw [iff_test (by omega:p^k*n<S.card+p),Test,Q]
  exact ⟨fun T r d D=>le_antisymm (T r d D) (size _ _ _),
    fun T r d D=>(T r d D).le⟩

#print axioms two
#print axioms full

end Profile

end Packing

end Torus.Compression
