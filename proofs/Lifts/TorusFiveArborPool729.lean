import TorusFiveArborPoolPartial
import TorusFiveTrioTwo
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

open Offset.Pool.Full Offset.Pool.Full.Threshold Offset.Pool.Full.Threshold.Example

def SharpCap (p k a d n s:ℕ) [Fact p.Prime]:Prop:=
  ∃(E:Finset (ℕ×ℕ)) (F:(ℕ×ℕ)→Point),E.card=s ∧
    (0,0)∈E ∧ (1,1)∈E ∧
    Cap (p^(a+k)) (p^n) (fun i:E=>F i.val) ∧ Partial p (a+k) d E F ∧
    (∀i∈E,(F i).1≡addr i [ZMOD (p:ℤ)^a] ∧ (F i).2≡(p:ℤ)^d*addr i [ZMOD (p:ℤ)^(a+d)]) ∧
    ¬Packed p k (a-1) E addr 0 1

theorem sharp_cap (P:2≤k) (A:k≤a) (D:s+boundary p k=2*p^k+2) (d:ℕ):
    SharpCap p k a d (a+heightIndex p k+d) s:=by
  let h:=k/2
  let r:=k-k/2
  have H:0<h:=by unfold h;omega
  have R:0<r:=by unfold r;omega
  have B:h+r=k:=by unfold r h;omega
  have K:0<k:=by omega
  obtain ⟨z,Z⟩:=Pencil.attained p K
  have O:=layout (p:=p) H R B
  refine ⟨grid p k h r,fun i=>actual p a d z i.1 i.2,?_,
    mem_grid.mpr (.inr (.inl ⟨rfl,mem_insert_self _ _⟩)),
    mem_grid.mpr (.inr (.inr ⟨rfl,?_⟩)),O.actual_cap Z K (Pencil.index_le p K) A d,
    O.partial_map Z.lip A d,fun _ _=>actual_span _ _ _ _ _ _,?_⟩
  · have T:=(Example.total (p:=p) H B)
    change s+(p^h+p^r)=2*p^k+2 at D
    omega
  · have:=big (p:=p) R
    have:=big (p:=p) K
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun V=>
      (show ¬p^r≤1 by omega) (Nat.le_of_dvd (by decide:0<1) V)⟩
  intro T
  obtain ⟨V,S⟩:=((fiber_single (L:=addr) (E:=grid p k h r) (p:=p) (X:=0)).take
    (a-1)).packing.mp T.2.1
  apply Example.fail (p:=p) H (by omega:h≤k) r V
  intro i X j Y N t Q
  apply S _ X _ Y N t
  have W (u:ℕ×ℕ):addr u≡head p (a-1) addr u [ZMOD (p:ℤ)^k]:=
    (head_eq p (a-1) addr u).symm.of_dvd (pow_dvd_pow _ (by omega))
  exact Int.ModEq.trans Q (((W j).sub (W i)).mul_left t)

theorem at729 :SharpCap 3 2 4 5 14 14:=by
  have Q:=sharp_cap (k:=2) (a:=4) (s:=14) (p:=3) le_rfl (by decide) (by decide) 5
  rw [Pencil.Trio.two_cost] at Q
  exact Q

#print axioms sharp_cap
#print axioms at729

end Lift

end SectionLine

end Torus.Compression
