import TorusFiveArborJumpChild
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

def Change (p m:ℕ) (z:ℕ→ℤ) (x j:ℕ):Prop:=
  ∃d:ℕ,¬DeepAt p j (m+1) d z x ∧ DeepAt p (j+1) (m+1) d z x

omit [Fact p.Prime] in
theorem entire (p m d x:ℕ) (z:ℕ→ℤ):DeepAt p 0 m d z x ↔ Deep p 0 m d z:=
  ⟨fun E u U=>E u U (by simp [Nat.ModEq,Nat.mod_one]),fun E u U _=>E u U⟩

theorem first (L:Lip p z) (i:ZMod p):
    Change p (m+1) z (put i x) 0 ↔ Rise p m z i:=by
  simp only [Change,at_child L,entire,Rise]

theorem later (L:Lip p z) (i:ZMod p):
    Change p (m+1) z (put i x) (j+1) ↔ Change p m (child z i) x j:=by
  simp only [Change,at_child L]

theorem tally (L:Lip p z) (X:x<p^(m+1)):
    steps p m z x=((range m).filter (Change p m z x)).card:=by
  induction m generalizing z x with
  | zero=>simp [steps]
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    rw [at_put,ih (L.sub i) U,card_filter,card_filter,sum_range_succ',add_comm]
    simp only [first L,later L]

omit [Fact p.Prime] in
theorem inside (E:DeepAt p j m d z x) (B:j≤k):DeepAt p k m d z x:=by
  intro u U A v V b L D
  exact E u U (A.of_dvd (pow_dvd_pow _ B)) v V b (B.trans L) D

omit [Fact p.Prime] in
theorem between (V:¬DeepAt p a (m+1) d z x) (U:DeepAt p b (m+1) d z x):
    ∃j,a≤j ∧ j<b ∧ Change p m z x j:=by
  induction b with
  | zero=>exact (V (inside U (by omega))).elim
  | succ b ih=>
    by_cases D:DeepAt p b (m+1) d z x
    · obtain ⟨j,J,N,T⟩:=ih D
      exact ⟨j,J,by omega,T⟩
    exact ⟨b,by by_contra! L;exact V (inside U (by omega)),by omega,d,D,U⟩

end Jump

end Torus.Chain.Canopy
