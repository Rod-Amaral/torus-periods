import TorusFiveArborLastAlone
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

def DeepPair (p m t:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∃y<p^(m+1), Exact p m ((y:ℤ)-x) ∧ (p:ℤ)^(m+t)∣z y-z x

theorem DeepPair.place (D:DeepPair p m t z x) (c:ℕ):
    ∃i≤c,∃r:ZMod p,(r≠0 ∨ i=c) ∧ ∃y<p^(m+1),Full p m (i+t) z r x y:=by
  obtain ⟨y,Y,E,V⟩:=D
  rw [add_comm,pow_add] at V
  obtain ⟨u,Q⟩:=V
  obtain ⟨⟨d,r⟩,A,L⟩:=some_class E (dvd_mul_right _ u) c
  obtain ⟨R,B⟩:=allowed_iff.mp A
  change d<c+1 at R
  change r≠0 ∨ d+1=c+1 at B
  change matchAt p d m r ((y:ℤ)-x) ((p:ℤ)^m*u) at L
  refine ⟨d,by omega,r,B.imp_right (fun P=>by omega),y,Y,E,?_⟩
  rw [matchAt,show m+1+(d+t)=t+(m+1+d) by omega,pow_add _ t,add_comm d t,pow_add _ t,
    Q,mul_assoc,mul_assoc ((p:ℤ)^t) _ _,mul_assoc ((p:ℤ)^t) _ _]
  exact L.mul_left'

omit [Fact p.Prime] in
theorem Rows.sub (K:Rows p m S) (L:T⊆S):Rows p m T :=
  fun _ X _ Y=>K _ (L X) _ (L Y)

noncomputable def held (p m t c i:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (S:Finset ℕ) (r:ZMod p) :=
  S.filter fun x=>(r≠0 ∨ i=c) ∧ ∃y<p^(m+1),Full p m (i+t) z r x y

theorem cover (A:∀x∈S,DeepPair p m t z x) (c:ℕ):
    S.card≤∑i∈range (c+1),∑r:ZMod p,(held p m t c i z S r).card:=by
  have E:S⊆(range (c+1)).biUnion fun i=>univ.biUnion (held p m t c i z S):=by
    intro x X
    obtain ⟨i,I,r,R,F⟩:=(A _ X).place c
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨r,mem_univ _,mem_filter.mpr ⟨X,R,F⟩⟩⟩
  exact (card_le_card E).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _=>card_biUnion_le))

end Last

end Torus.Chain.Canopy
