import TorusFiveArborSeedHeight
import TorusFiveArborDivideTail
import TorusFiveRowDigit
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

def Rise (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ZMod p):Prop:=
  ∃d:ℕ,¬Deep p 0 (m+2) d z ∧ Deep p 0 (m+1) d (child z i)

noncomputable def steps (p:ℕ) [Fact p.Prime]:ℕ→(ℕ→ℤ)→ℕ→ℕ
  | 0,_,_=>0
  | m+1,z,x=>(if Rise p m z (x:ZMod p) then 1 else 0)+steps p m (child z (x:ZMod p)) (x/p)

theorem at_put (m:ℕ) (z:ℕ→ℤ) (i:ZMod p) (x:ℕ):
    steps p (m+1) z (put i x)=(if Rise p m z i then 1 else 0)+steps p m (child z i) x:=by
  rw [steps,put_cast,put_div]

omit [Fact p.Prime] in
theorem bottom (L:Lip p z) (m:ℕ):Deep p 0 m 0 z:=fun _ _ _ _ _ _ X=>L X

theorem deep_one (L:Lip p z):Deep p 0 (m+1) 1 z ↔ Quiet p (m+1) z:=by
  constructor
  · intro E
    have V:Deep p 0 (0+(m+1)) 1 z:=by simpa using E
    have I:Torus.Pencil.Arbor.Depth.Peaks.Within p m 0 0 z z 0:=by
      refine ⟨by simp,?_⟩
      intro i _ j _
      simp
    intro x X r R
    exact V.silent I x X 0 (by decide) r (mem_units.mp R)
  exact fun Q _ X _ Y _ _ U=>Quiet.deep L Q X Y U

omit [Fact p.Prime] in
theorem more (E:Deep p 0 m (d+1) z):Deep p 0 m 1 z:=by
  intro x X y Y j J D
  exact (pow_dvd_pow _ (by omega:j+1≤j+(d+1))).trans (E x X y Y j J D)

theorem rise_iff (L:Lip p z) (U:¬Quiet p (m+2) z):
    Rise p m z I ↔ Quiet p (m+1) (child z I):=by
  constructor
  · rintro ⟨d,N,E⟩
    cases d with
    | zero=>exact (N (bottom L _)).elim
    | succ d=>exact (deep_one (L.sub I)).mp (more E)
  exact fun Q=>⟨1,fun E=>U ((deep_one L).mp E),(deep_one (L.sub I)).mpr Q⟩

end Jump

end Torus.Chain.Canopy
